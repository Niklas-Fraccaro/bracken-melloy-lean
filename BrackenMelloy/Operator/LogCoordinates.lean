module

public import BrackenMelloy.Basic
public import BrackenMelloy.Analysis.IntegralOperator
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Logarithmic coordinates on the half-line

The unitary change of variables is `Lf(x) = exp(x/2) f(exp x)`.
The measure on the source is Lebesgue measure restricted to `(0,∞)`;
the target uses ordinary Lebesgue measure. Null-set compatibility follows
from the change-of-variables theorem for differentiable real maps.
-/

@[expose] public section

noncomputable section

namespace BrackenMelloy

open MeasureTheory Set Real
open scoped ENNReal

theorem quasiMeasurePreserving_exp : QuasiMeasurePreserving Real.exp volume halfLineMeasure := by
  refine ⟨Real.measurable_exp.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  rw [Measure.map_apply Real.measurable_exp hs]
  have hzero : volume (s ∩ Ioi 0) = 0 := by
    simpa [halfLineMeasure, Measure.restrict_apply hs] using hs0
  have heq : Real.exp ⁻¹' s = Real.log '' (s ∩ Ioi 0) := by
    ext x
    constructor
    · intro hx
      exact ⟨Real.exp x, ⟨hx, Real.exp_pos x⟩, Real.log_exp x⟩
    · rintro ⟨y, ⟨hys, hypos⟩, rfl⟩
      simpa [Real.exp_log hypos] using hys
  rw [heq]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun x hx => (Real.differentiableAt_log (ne_of_gt hx.2)).differentiableWithinAt) hzero

theorem quasiMeasurePreserving_log : QuasiMeasurePreserving Real.log halfLineMeasure volume := by
  refine ⟨Real.measurable_log.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  rw [Measure.map_apply Real.measurable_log hs, halfLineMeasure,
    Measure.restrict_apply (Real.measurable_log hs)]
  have heq : Real.log ⁻¹' s ∩ Ioi 0 = Real.exp '' s := by
    ext x
    constructor
    · rintro ⟨hx, hxpos⟩
      exact ⟨Real.log x, hx, Real.exp_log hxpos⟩
    · rintro ⟨y, hys, rfl⟩
      exact ⟨by simpa using hys, Real.exp_pos y⟩
  rw [heq]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    Real.differentiable_exp.differentiableOn hs0

/-- The pointwise logarithmic-coordinate change, before passage to `Lp`. -/
def logPull (f : ℝ → ℂ) (x : ℝ) : ℂ := (Real.exp (x / 2) : ℂ) * f (Real.exp x)

/-- The inverse pointwise coordinate change; only its values on `(0,∞)` are used. -/
def expPull (g : ℝ → ℂ) (p : ℝ) : ℂ :=
  (Real.exp (-(Real.log p) / 2) : ℂ) * g (Real.log p)

theorem logPull_norm_sq (f : ℝ → ℂ) (x : ℝ) :
    ‖logPull f x‖ ^ 2 = Real.exp x * ‖f (Real.exp x)‖ ^ 2 := by
  have hexp : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [logPull, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, hexp]

theorem expPull_norm_sq (g : ℝ → ℂ) {p : ℝ} (hp : 0 < p) :
    ‖expPull g p‖ ^ 2 = p⁻¹ * ‖g (Real.log p)‖ ^ 2 := by
  have hexp : Real.exp (-(Real.log p) / 2) ^ 2 = p⁻¹ := by
    rw [sq, ← Real.exp_add]
    have harg : -(Real.log p) / 2 + -(Real.log p) / 2 = -(Real.log p) := by ring
    rw [harg, Real.exp_neg, Real.exp_log hp]
  simp only [expPull, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, hexp]

theorem logPull_memLp (f : H) : MemLp (logPull f) 2 volume := by
  have hmeas : AEStronglyMeasurable (logPull f) volume := by
    apply AEStronglyMeasurable.mul
    · exact (show Continuous (fun x : ℝ => (Real.exp (x / 2) : ℂ)) by fun_prop).aestronglyMeasurable
    · exact (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving quasiMeasurePreserving_exp
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hcomp := (integrable_comp_exp (fun p => ‖f p‖ ^ 2)).2 hsq
  simpa only [smul_eq_mul, ← logPull_norm_sq f] using hcomp

theorem expPull_memLp (g : LogH) : MemLp (expPull g) 2 halfLineMeasure := by
  have hmeas : AEStronglyMeasurable (expPull g) halfLineMeasure := by
    apply AEStronglyMeasurable.mul
    · exact (show Measurable (fun p : ℝ => (Real.exp (-(Real.log p) / 2) : ℂ)) by
        fun_prop).aestronglyMeasurable
    · exact (Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving quasiMeasurePreserving_log
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hcomp := (integrableOn_comp_log_Ioi_zero (fun x => ‖g x‖ ^ 2)).2 hsq
  apply hcomp.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  simpa only [smul_eq_mul] using (expPull_norm_sq g hp).symm

/-- The coordinate change on actual `L²` equivalence classes. -/
def logTransform (f : H) : LogH := (logPull_memLp f).toLp (logPull f)

def expTransform (g : LogH) : H := (expPull_memLp g).toLp (expPull g)

theorem logTransform_coeFn (f : H) : logTransform f =ᵐ[volume] logPull f :=
  MemLp.coeFn_toLp _

theorem expTransform_coeFn (g : LogH) : expTransform g =ᵐ[halfLineMeasure] expPull g :=
  MemLp.coeFn_toLp _

theorem logTransform_add (f g : H) : logTransform (f + g) = logTransform f + logTransform g := by
  unfold logTransform
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr _ _
  filter_upwards [quasiMeasurePreserving_exp.ae_eq_comp (Lp.coeFn_add f g)] with x hx
  simp only [logPull, Pi.add_apply, Function.comp_apply] at hx ⊢
  rw [hx, mul_add]

theorem logTransform_smul (c : ℂ) (f : H) : logTransform (c • f) = c • logTransform f := by
  unfold logTransform
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr _ _
  filter_upwards [quasiMeasurePreserving_exp.ae_eq_comp (Lp.coeFn_smul c f)] with x hx
  simp only [logPull, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hx ⊢
  rw [hx]
  ring

theorem expPull_logPull (f : ℝ → ℂ) {p : ℝ} (hp : 0 < p) : expPull (logPull f) p = f p := by
  simp only [expPull, logPull, Real.exp_log hp]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have harg : -(Real.log p) / 2 + Real.log p / 2 = 0 := by ring
  rw [harg, Real.exp_zero, Complex.ofReal_one, one_mul]

theorem logPull_expPull (g : ℝ → ℂ) (x : ℝ) : logPull (expPull g) x = g x := by
  simp only [logPull, expPull, Real.log_exp]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have harg : x / 2 + -x / 2 = 0 := by ring
  rw [harg, Real.exp_zero, Complex.ofReal_one, one_mul]

@[simp] theorem expTransform_logTransform (f : H) : expTransform (logTransform f) = f := by
  apply Lp.ext
  filter_upwards [expTransform_coeFn (logTransform f),
    quasiMeasurePreserving_log.ae_eq_comp (logTransform_coeFn f),
    ae_restrict_mem measurableSet_Ioi] with p hp hcomp hpos
  dsimp only [Function.comp_apply] at hcomp
  rw [hp]
  change (Real.exp (-(Real.log p) / 2) : ℂ) * logTransform f (Real.log p) = f p
  rw [hcomp]
  exact expPull_logPull f hpos

@[simp] theorem logTransform_expTransform (g : LogH) : logTransform (expTransform g) = g := by
  apply Lp.ext
  filter_upwards [logTransform_coeFn (expTransform g),
    quasiMeasurePreserving_exp.ae_eq_comp (expTransform_coeFn g)] with x hx hcomp
  dsimp only [Function.comp_apply] at hcomp
  rw [hx]
  change (Real.exp (x / 2) : ℂ) * expTransform g (Real.exp x) = g x
  rw [hcomp]
  exact logPull_expPull g x

theorem norm_logTransform (f : H) : ‖logTransform f‖ = ‖f‖ := by
  have hsq : ‖logTransform f‖ ^ 2 = ‖f‖ ^ 2 := by
    calc
      ‖logTransform f‖ ^ 2 = ∫ x, ‖logPull f x‖ ^ 2 := by
        rw [Analysis.L2_norm_sq_eq]
        exact integral_congr_ae ((logTransform_coeFn f).mono fun _ hx =>
          congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
      _ = ∫ x, Real.exp x * ‖f (Real.exp x)‖ ^ 2 := by
        simp only [logPull_norm_sq]
      _ = ∫ p in Ioi 0, ‖f p‖ ^ 2 := by
        simpa only [smul_eq_mul] using integral_comp_exp (fun p => ‖f p‖ ^ 2)
      _ = ‖f‖ ^ 2 := (Analysis.L2_norm_sq_eq f).symm
  nlinarith [norm_nonneg (logTransform f), norm_nonneg f]

/-- The unitary logarithmic change of variables from the paper. -/
def logCoordinates : H ≃ₗᵢ[ℂ] LogH where
  toFun := logTransform
  invFun := expTransform
  left_inv := expTransform_logTransform
  right_inv := logTransform_expTransform
  map_add' := logTransform_add
  map_smul' := logTransform_smul
  norm_map' := norm_logTransform

theorem logCoordinates_coeFn (f : H) :
    logCoordinates f =ᵐ[volume] fun x => (Real.exp (x / 2) : ℂ) * f (Real.exp x) :=
  logTransform_coeFn f

theorem logCoordinates_symm_coeFn (g : LogH) :
    logCoordinates.symm g =ᵐ[halfLineMeasure]
      fun p => (Real.exp (-(Real.log p) / 2) : ℂ) * g (Real.log p) :=
  expTransform_coeFn g

end BrackenMelloy
