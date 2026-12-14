module

public import BrackenMelloy.KernelBounds
public import BrackenMelloy.Complex.EntireIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Entire continuation of the integral kernel -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace BrackenMelloy

theorem differentiable_entireKernelIntegral (f : H) :
    Differentiable ℂ (entireKernelIntegral f) := by
  apply ComplexAnalysis.differentiable_integral_of_entire_of_locally_dominated
    (μ := halfLineMeasure) (F := fun (z : ℂ) (q : ℝ) => kernelComplex z q * f q)
  · intro q
    exact (differentiable_kernelComplex (q : ℂ)).mul_const (f q)
  · intro z
    have hc : Continuous (fun q : ℝ => kernelComplex z q) :=
      continuous_kernelComplex.comp (continuous_const.prodMk Complex.continuous_ofReal)
    exact hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  · intro R hR
    obtain ⟨C, hC, hbound⟩ := kernelComplex_uniform_bound R hR
    refine ⟨fun q => (C * (1 + q)⁻¹) * ‖f q‖,
      (memLp_inv_one_add.const_mul C).integrable_mul (Lp.memLp f).norm, ?_⟩
    filter_upwards [show ∀ᵐ q ∂halfLineMeasure, q ∈ Ioi (0 : ℝ) from
      ae_restrict_mem measurableSet_Ioi] with q hq
    intro z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [div_eq_mul_inv] using hbound z hz q hq) (norm_nonneg _)

/-- Evaluation of the pointwise kernel integral is a bounded linear functional
on the original half-line L² space. -/
def kernelIntegralCLM (z : ℂ) : H →L[ℂ] ℂ :=
  innerSL ℂ (star ((memLp_kernelComplex_row z).toLp (fun q : ℝ => kernelComplex z q)))

theorem kernelIntegralCLM_apply (z : ℂ) (f : H) :
    kernelIntegralCLM z f = entireKernelIntegral f z := by
  unfold kernelIntegralCLM entireKernelIntegral
  change inner ℂ (star ((memLp_kernelComplex_row z).toLp _)) f = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star ((memLp_kernelComplex_row z).toLp _),
    (memLp_kernelComplex_row z).coeFn_toLp] with q hstar hrow
  simp only [hstar, Pi.star_apply, hrow, RCLike.inner_apply', ← RCLike.star_def, star_star]

/-- The uniqueness assertion in the paper does not involve the operator:
an L² class on the half-line has at most one entire representative. -/
theorem entireRepresentative_unique {f : H} {F G : ℂ → ℂ}
    (hF : IsEntireRepresentative f F) (hG : IsEntireRepresentative f G) : F = G := by
  have heq : EqOn (fun p : ℝ => F (p : ℂ)) (fun p : ℝ => G (p : ℂ)) (Ioi 0) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) (hF.2.trans hG.2.symm) isOpen_Ioi
    · exact (hF.1.continuous.comp Complex.continuous_ofReal).continuousOn
    · exact (hG.1.continuous.comp Complex.continuous_ofReal).continuousOn
  let t : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1)
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    apply Filter.Eventually.of_forall
    intro n
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    dsimp [t]
    exact one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  apply AnalyticOnNhd.eq_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF.1)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG.1)
  apply ht.frequently
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro n
  have h := heq (x := 1 / ((n : ℝ) + 1)) (by simp only [mem_Ioi]; positivity)
  simpa only [t, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_natCast] using h

end BrackenMelloy
