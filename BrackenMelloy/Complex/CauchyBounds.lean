module

public import BrackenMelloy.Basic
public import BrackenMelloy.Analysis.IntegralOperator
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # L² estimates for half-line Cauchy transforms

The estimates are proved for arbitrary L² densities. Constants for derivatives
are deliberately allowed to be larger than the sharp constants in the paper.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace BrackenMelloy.ComplexAnalysis

lemma cauchyKernel_norm_sq (z : ℂ) (q : ℝ) :
    ‖((q : ℂ) - z)⁻¹‖ ^ 2 = ((q - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
  rw [norm_inv, inv_pow, Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, zero_sub]
  ring

lemma inv_sq_add_sq_rescale {y : ℝ} (hy : y ≠ 0) (x : ℝ) :
    (x ^ 2 + y ^ 2)⁻¹ = (y ^ 2)⁻¹ * (1 + (y⁻¹ * x) ^ 2)⁻¹ := by
  field_simp
  ring

lemma integrable_cauchyKernel_norm_sq {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun q : ℝ => ‖((q : ℂ) - z)⁻¹‖ ^ 2) := by
  have hi := ((integrable_inv_one_add_mul_sq (inv_ne_zero hz)).comp_sub_right z.re).const_mul
    ((z.im ^ 2)⁻¹)
  simpa only [cauchyKernel_norm_sq, inv_sq_add_sq_rescale hz] using hi

/-- The full-line Cauchy-kernel integral, including the exact dependence on height. -/
theorem integral_cauchyKernel_norm_sq {z : ℂ} (hz : z.im ≠ 0) :
    (∫ q : ℝ, ‖((q : ℂ) - z)⁻¹‖ ^ 2) = Real.pi / |z.im| := by
  simp_rw [cauchyKernel_norm_sq, inv_sq_add_sq_rescale hz]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun q : ℝ => (1 + (z.im⁻¹ * q) ^ 2)⁻¹) z.re,
    integral_univ_inv_one_add_mul_sq]
  rw [abs_inv, div_inv_eq_mul, ← sq_abs]
  field_simp

lemma memLp_cauchyKernel_offAxis {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (fun q : ℝ => ((q : ℂ) - z)⁻¹) 2 halfLineMeasure := by
  have hm : Measurable (fun q : ℝ => ((q : ℂ) - z)⁻¹) := by fun_prop
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  exact (integrable_cauchyKernel_norm_sq hz).integrableOn

lemma integral_cauchyKernel_norm_sq_le {z : ℂ} (hz : z.im ≠ 0) :
    (∫ q : ℝ, ‖((q : ℂ) - z)⁻¹‖ ^ 2 ∂halfLineMeasure) ≤ Real.pi / |z.im| := by
  rw [← integral_cauchyKernel_norm_sq hz]
  exact setIntegral_le_integral (integrable_cauchyKernel_norm_sq hz)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

lemma cauchyKernel_norm_le_inv_im {z : ℂ} (hz : z.im ≠ 0) (q : ℝ) :
    ‖((q : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (abs_pos.mpr hz)
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
    Complex.abs_im_le_norm ((q : ℂ) - z)

lemma memLp_cauchyDerivativeKernel_offAxis {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (fun q : ℝ => ((q : ℂ) - z)⁻¹ ^ 2) 2 halfLineMeasure := by
  apply ((memLp_cauchyKernel_offAxis hz).norm.const_mul |z.im|⁻¹).of_le
    (by fun_prop)
  apply Filter.Eventually.of_forall
  intro q
  rw [norm_pow, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (norm_nonneg _)]
  calc
    ‖((q : ℂ) - z)⁻¹‖ ^ 2 = ‖((q : ℂ) - z)⁻¹‖ * ‖((q : ℂ) - z)⁻¹‖ := by ring
    _ ≤ |z.im|⁻¹ * ‖((q : ℂ) - z)⁻¹‖ :=
      mul_le_mul_of_nonneg_right (cauchyKernel_norm_le_inv_im hz q) (norm_nonneg _)

/-- Cauchy–Schwarz for the ordinary, unnormalized Cauchy integral. -/
theorem norm_cauchyIntegral_sq_le {f : ℝ → ℂ} (hf : MemLp f 2 halfLineMeasure)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖∫ q : ℝ, f q / ((q : ℂ) - z) ∂halfLineMeasure‖ ^ 2 ≤
      (Real.pi / |z.im|) * (∫ q : ℝ, ‖f q‖ ^ 2 ∂halfLineMeasure) := by
  have h := Analysis.norm_integral_mul_sq_le _ f (memLp_cauchyKernel_offAxis hz) hf
  simp_rw [mul_comm (((_ : ℂ) - z)⁻¹), ← div_eq_mul_inv] at h
  exact h.trans (mul_le_mul_of_nonneg_right (integral_cauchyKernel_norm_sq_le hz)
    (integral_nonneg fun _ => sq_nonneg _))

lemma integral_cauchyDerivativeKernel_norm_sq_le {z : ℂ} (hz : z.im ≠ 0) :
    (∫ q : ℝ, ‖((q : ℂ) - z)⁻¹ ^ 2‖ ^ 2 ∂halfLineMeasure) ≤
      Real.pi / |z.im| ^ 3 := by
  have hi := (memLp_two_iff_integrable_sq_norm
    (memLp_cauchyDerivativeKernel_offAxis hz).aestronglyMeasurable).mp
    (memLp_cauchyDerivativeKernel_offAxis hz)
  have hj : Integrable (fun q : ℝ => ‖((q : ℂ) - z)⁻¹‖ ^ 2) halfLineMeasure :=
    (integrable_cauchyKernel_norm_sq hz).integrableOn
  have hbound : (∫ q : ℝ, ‖((q : ℂ) - z)⁻¹ ^ 2‖ ^ 2 ∂halfLineMeasure) ≤
      |z.im|⁻¹ ^ 2 * (∫ q : ℝ, ‖((q : ℂ) - z)⁻¹‖ ^ 2 ∂halfLineMeasure) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hi (hj.const_mul _)
    apply Filter.Eventually.of_forall
    intro q
    change ‖((q : ℂ) - z)⁻¹ ^ 2‖ ^ 2 ≤ |z.im|⁻¹ ^ 2 * ‖((q : ℂ) - z)⁻¹‖ ^ 2
    rw [norm_pow]
    have h := pow_le_pow_left₀ (norm_nonneg _) (cauchyKernel_norm_le_inv_im hz q) 2
    nlinarith [sq_nonneg ‖((q : ℂ) - z)⁻¹‖]
  calc
    _ ≤ |z.im|⁻¹ ^ 2 * (∫ q : ℝ, ‖((q : ℂ) - z)⁻¹‖ ^ 2 ∂halfLineMeasure) := hbound
    _ ≤ |z.im|⁻¹ ^ 2 * (Real.pi / |z.im|) :=
      mul_le_mul_of_nonneg_left (integral_cauchyKernel_norm_sq_le hz) (sq_nonneg _)
    _ = _ := by ring

/-- The derivative integral has the required `|Im z|^{-3/2}` bound. -/
theorem norm_cauchyDerivativeIntegral_sq_le {f : ℝ → ℂ}
    (hf : MemLp f 2 halfLineMeasure) {z : ℂ} (hz : z.im ≠ 0) :
    ‖∫ q : ℝ, ((q : ℂ) - z)⁻¹ ^ 2 * f q ∂halfLineMeasure‖ ^ 2 ≤
      (Real.pi / |z.im| ^ 3) * (∫ q : ℝ, ‖f q‖ ^ 2 ∂halfLineMeasure) := by
  exact (Analysis.norm_integral_mul_sq_le _ f (memLp_cauchyDerivativeKernel_offAxis hz) hf).trans
    (mul_le_mul_of_nonneg_right (integral_cauchyDerivativeKernel_norm_sq_le hz)
      (integral_nonneg fun _ => sq_nonneg _))

lemma cauchyKernel_nearby_bound {z w : ℂ} (hz : z.im ≠ 0)
    (hw : ‖w - z‖ < |z.im| / 2) (q : ℝ) :
    ‖((q : ℂ) - w)⁻¹‖ ≤ 2 * ‖((q : ℂ) - z)⁻¹‖ := by
  have hy : 0 < |z.im| := abs_pos.mpr hz
  have hdist : |z.im| ≤ ‖(q : ℂ) - z‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((q : ℂ) - z)
  have htri : ‖(q : ℂ) - z‖ ≤ ‖(q : ℂ) - w‖ + ‖w - z‖ := by
    convert norm_add_le ((q : ℂ) - w) (w - z) using 1; congr 1; ring
  have hlower : ‖(q : ℂ) - z‖ / 2 ≤ ‖(q : ℂ) - w‖ := by linarith
  rw [norm_inv, norm_inv]
  calc
    ‖(q : ℂ) - w‖⁻¹ ≤ (‖(q : ℂ) - z‖ / 2)⁻¹ := inv_anti₀ (by linarith) hlower
    _ = 2 * ‖(q : ℂ) - z‖⁻¹ := by ring

/-- Differentiation under the actual Cauchy integral, with no regularity
assumption on the L² density. -/
theorem hasDerivAt_cauchyIntegral {f : ℝ → ℂ} (hf : MemLp f 2 halfLineMeasure)
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun w : ℂ => ∫ q : ℝ, f q / ((q : ℂ) - w) ∂halfLineMeasure)
      (∫ q : ℝ, ((q : ℂ) - z)⁻¹ ^ 2 * f q ∂halfLineMeasure) z := by
  let r : ℝ := |z.im| / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hqz (q : ℝ) : (q : ℂ) - z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at this
    exact hz this
  have hi : Integrable (fun q : ℝ => f q / ((q : ℂ) - z)) halfLineMeasure := by
    convert hf.integrable_mul (memLp_cauchyKernel_offAxis hz) using 1
    ext q
    exact div_eq_mul_inv _ _
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := halfLineMeasure) (s := Metric.ball z r)
    (F := fun (w : ℂ) (q : ℝ) => f q / ((q : ℂ) - w))
    (F' := fun (w : ℂ) (q : ℝ) => ((q : ℂ) - w)⁻¹ ^ 2 * f q)
    (bound := fun q : ℝ => 4 * (‖((q : ℂ) - z)⁻¹ ^ 2‖ * ‖f q‖))
    (Metric.ball_mem_nhds z hr) ?_ hi ?_ ?_ ?_ ?_).2
  · apply Filter.Eventually.of_forall
    intro w
    convert hf.aestronglyMeasurable.mul (by fun_prop : AEStronglyMeasurable
        (fun q : ℝ => ((q : ℂ) - w)⁻¹) halfLineMeasure) using 1
    ext q
    exact div_eq_mul_inv _ _
  · exact (by fun_prop : AEStronglyMeasurable
      (fun q : ℝ => ((q : ℂ) - z)⁻¹ ^ 2) halfLineMeasure).mul hf.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro q w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hb := cauchyKernel_nearby_bound hz hw q
    rw [norm_mul, norm_pow, norm_pow]
    have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
    nlinarith [norm_nonneg (f q)]
  · exact ((memLp_cauchyDerivativeKernel_offAxis hz).norm.integrable_mul hf.norm).const_mul 4
  · apply Filter.Eventually.of_forall
    intro q w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hqw : (q : ℂ) - w ≠ 0 := by
      intro h
      have heq : w = (q : ℂ) := (sub_eq_zero.mp h).symm
      subst w
      have hh := Complex.abs_im_le_norm ((q : ℂ) - z)
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at hh
      dsimp [r] at hw
      have : 0 < |z.im| := abs_pos.mpr hz
      linarith
    have hd := ((hasDerivAt_const w (q : ℂ)).sub (hasDerivAt_id w)).inv hqw
    have hd' := hd.mul_const (f q)
    convert hd' using 1 <;> simp only [zero_sub, neg_neg, div_eq_mul_inv, one_mul, inv_pow, Pi.inv_apply,
      Pi.sub_apply, id_eq]
    · ext u
      ring

end BrackenMelloy.ComplexAnalysis
