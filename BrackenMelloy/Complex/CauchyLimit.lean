module

public import BrackenMelloy.Complex.CauchyBounds
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Decay of Cauchy transforms up the imaginary axis

A uniformly bounded family of L² functionals converges to zero on the dense
subspace of integrable simple functions. Equicontinuity extends the limit to
all of L². This replaces the explicit two-cutoff argument in the manuscript.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace BrackenMelloy.ComplexAnalysis

/-- The unnormalized Cauchy integral as a bounded functional. -/
def cauchyIntegralCLM (z : ℂ) (hz : z.im ≠ 0) : H →L[ℂ] ℂ :=
  innerSL ℂ (star ((memLp_cauchyKernel_offAxis hz).toLp (fun q : ℝ => ((q : ℂ) - z)⁻¹)))

lemma cauchyIntegralCLM_apply (z : ℂ) (hz : z.im ≠ 0) (f : H) :
    cauchyIntegralCLM z hz f = ∫ q : ℝ, f q / ((q : ℂ) - z) ∂halfLineMeasure := by
  unfold cauchyIntegralCLM
  change inner ℂ (star ((memLp_cauchyKernel_offAxis hz).toLp _)) f = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star ((memLp_cauchyKernel_offAxis hz).toLp _),
    (memLp_cauchyKernel_offAxis hz).coeFn_toLp] with q hstar hrow
  simp only [hstar, Pi.star_apply, hrow, RCLike.inner_apply', ← RCLike.star_def, star_star,
    div_eq_mul_inv, mul_comm]

lemma norm_cauchyIntegralCLM_le (z : ℂ) (hz : z.im ≠ 0) :
    ‖cauchyIntegralCLM z hz‖ ≤ Real.sqrt (Real.pi / |z.im|) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [cauchyIntegralCLM_apply, mul_pow, Real.sq_sqrt (by positivity), Analysis.L2_norm_sq_eq]
  exact norm_cauchyIntegral_sq_le (Lp.memLp f) hz

private lemma max_one_pos (R : ℝ) : 0 < max 1 R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Using `max 1 R` makes the family uniformly bounded for all parameters. -/
def scaledCauchyIntegralCLM (R : ℝ) : H →L[ℂ] ℂ :=
  (Real.sqrt (max 1 R) : ℂ) • cauchyIntegralCLM ((max 1 R : ℝ) * Complex.I)
    (by simpa using (max_one_pos R).ne')

lemma norm_scaledCauchyIntegralCLM_le (R : ℝ) :
    ‖scaledCauchyIntegralCLM R‖ ≤ Real.sqrt Real.pi := by
  have hM := max_one_pos R
  have hs : Real.sqrt (max 1 R) * Real.sqrt (Real.pi / max 1 R) = Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul hM.le]
    congr 1
    field_simp
  unfold scaledCauchyIntegralCLM
  rw [norm_smul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (max 1 R) * Real.sqrt (Real.pi / max 1 R) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, abs_of_pos hM] using
        norm_cauchyIntegralCLM_le ((max 1 R : ℝ) * Complex.I) (by simpa using hM.ne')
    _ = _ := hs

lemma norm_cauchyIntegralCLM_le_L1 (z : ℂ) (hz : z.im ≠ 0) (f : H)
    (hf : Integrable (f : ℝ → ℂ) halfLineMeasure) :
    ‖cauchyIntegralCLM z hz f‖ ≤ |z.im|⁻¹ * ∫ q : ℝ, ‖f q‖ ∂halfLineMeasure := by
  rw [cauchyIntegralCLM_apply]
  have hi : Integrable (fun q : ℝ => f q / ((q : ℂ) - z)) halfLineMeasure := by
    convert (Lp.memLp f).integrable_mul (memLp_cauchyKernel_offAxis hz) using 1
    ext q
    exact div_eq_mul_inv _ _
  calc
    _ ≤ ∫ q : ℝ, ‖f q / ((q : ℂ) - z)‖ ∂halfLineMeasure := norm_integral_le_integral_norm _
    _ ≤ |z.im|⁻¹ * ∫ q : ℝ, ‖f q‖ ∂halfLineMeasure := by
      rw [← integral_const_mul]
      apply integral_mono_ae hi.norm (hf.norm.const_mul _)
      apply Filter.Eventually.of_forall
      intro q
      simpa only [div_eq_mul_inv, norm_mul, mul_comm] using
        mul_le_mul_of_nonneg_right (cauchyKernel_norm_le_inv_im hz q) (norm_nonneg (f q))

lemma tendsto_scaledCauchyIntegral_of_integrable (f : H)
    (hf : Integrable (f : ℝ → ℂ) halfLineMeasure) :
    Tendsto (fun R : ℝ => scaledCauchyIntegralCLM R f) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ => (Real.sqrt (max 1 R))⁻¹ *
      (∫ q : ℝ, ‖f q‖ ∂halfLineMeasure)) atTop (𝓝 0) := by
    have hmax : Tendsto (fun R : ℝ => max 1 R) atTop atTop :=
      tendsto_atTop_mono (fun R => le_max_right 1 R) tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hmax)).mul_const
      (∫ q : ℝ, ‖f q‖ ∂halfLineMeasure)
  apply squeeze_zero_norm (fun R => ?_) hlim
  have hM := max_one_pos R
  have hcoef : Real.sqrt (max 1 R) * (max 1 R)⁻¹ = (Real.sqrt (max 1 R))⁻¹ := by
    have hs : Real.sqrt (max 1 R) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    field_simp
    nlinarith [Real.sq_sqrt hM.le]
  unfold scaledCauchyIntegralCLM
  change ‖(Real.sqrt (max 1 R) : ℂ) • cauchyIntegralCLM ((max 1 R : ℝ) * Complex.I) _ f‖ ≤ _
  rw [norm_smul, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (max 1 R) * ((max 1 R)⁻¹ * ∫ q : ℝ, ‖f q‖ ∂halfLineMeasure) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, abs_of_pos hM] using
        norm_cauchyIntegralCLM_le_L1 ((max 1 R : ℝ) * Complex.I) (by simpa using hM.ne') f hf
    _ = _ := by rw [← mul_assoc, hcoef]

/-- The decisive improvement over the plain Cauchy–Schwarz bound. -/
theorem tendsto_scaledCauchyIntegralCLM (f : H) :
    Tendsto (fun R : ℝ => scaledCauchyIntegralCLM R f) atTop (𝓝 0) := by
  have hequi : Equicontinuous (fun R : ℝ => (scaledCauchyIntegralCLM R : H → ℂ)) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ ⟨Real.sqrt Real.pi, Real.sqrt_nonneg _⟩
    intro R
    exact (scaledCauchyIntegralCLM R).lipschitzWith.weaken (by
      exact_mod_cast norm_scaledCauchyIntegralCLM_le R)
  have hclosed : IsClosed {f : H | Tendsto
      (fun R : ℝ => scaledCauchyIntegralCLM R f) atTop (𝓝 0)} :=
    hequi.isClosed_setOfPred_tendsto continuous_const
  refine (Lp.simpleFunc.denseRange (E := ℂ) (μ := halfLineMeasure)
    (by norm_num : (2 : ENNReal) ≠ ∞)).induction_on f hclosed ?_
  intro g
  apply tendsto_scaledCauchyIntegral_of_integrable
  exact ((SimpleFunc.memLp_iff_integrable (by norm_num : (2 : ENNReal) ≠ ∞)).mp
    (Lp.simpleFunc.memLp g)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun g)

/-- For every L² density, `sqrt R` times its Cauchy integral at `i R` tends to zero. -/
theorem tendsto_sqrt_mul_cauchyIntegral (f : H) :
    Tendsto (fun R : ℝ => (Real.sqrt R : ℂ) *
      ∫ q : ℝ, f q / ((q : ℂ) - (R : ℂ) * Complex.I) ∂halfLineMeasure) atTop (𝓝 0) := by
  apply (tendsto_scaledCauchyIntegralCLM f).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  simp [scaledCauchyIntegralCLM, max_eq_right hR, cauchyIntegralCLM_apply]

end BrackenMelloy.ComplexAnalysis
