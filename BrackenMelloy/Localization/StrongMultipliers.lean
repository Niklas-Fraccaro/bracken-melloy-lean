module

public import BrackenMelloy.Localization.TailContour
public import BrackenMelloy.Analysis.IntegralOperator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong convergence of bounded multipliers and removal of regularization -/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace BrackenMelloy

/-- Bounded pointwise convergence of scalar multipliers implies strong
convergence on `L²`, for an arbitrary measure space. -/
theorem tendsto_mulL2_of_ae_tendsto
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (m : ℕ → X → ℂ) (m₀ : X → ℂ)
    (hm : ∀ n, MemLp (m n) ∞ μ) (hm₀ : MemLp m₀ ∞ μ)
    {C : ℝ} (_hC : 0 ≤ C)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖m n x‖ ≤ C)
    (hbound₀ : ∀ᵐ x ∂μ, ‖m₀ x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ m n x) atTop (𝓝 (m₀ x)))
    (f : Lp ℂ 2 μ) :
    Tendsto (fun n ↦ mulL2 (m n) (hm n) f) atTop (𝓝 (mulL2 m₀ hm₀ f)) := by
  let F : ℕ → X → ℝ := fun n x ↦ ‖(m n x - m₀ x) * f x‖ ^ 2
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (((hm n).aestronglyMeasurable.sub hm₀.aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)).norm.pow 2
  have hmajor : Integrable (fun x ↦ (2 * C) ^ 2 * ‖f x‖ ^ 2) μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).const_mul _
  have hFbound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ (2 * C) ^ 2 * ‖f x‖ ^ 2 := by
    filter_upwards [hbound n, hbound₀] with x hx hx₀
    have hdiff : ‖m n x - m₀ x‖ ≤ 2 * C :=
      (norm_sub_le _ _).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hdiff (norm_nonneg (f x))
    have hsq := pow_le_pow_left₀ (norm_nonneg ((m n x - m₀ x) * f x))
      (by simpa only [norm_mul] using hmul) 2
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [mul_pow] using hsq
  have hFlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    simpa only [F, sub_self, zero_mul, norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by norm_num)] using
      ((hx.sub (tendsto_const_nhds (x := m₀ x))).mul_const (f x)).norm.pow 2
  have hInt := tendsto_integral_of_dominated_convergence
    (fun x ↦ (2 * C) ^ 2 * ‖f x‖ ^ 2) hFmeas hmajor hFbound hFlim
  have hnorm (n : ℕ) : ‖mulL2 (m n) (hm n) f - mulL2 m₀ hm₀ f‖ ^ 2 = ∫ x, F n x ∂μ := by
    rw [Analysis.L2_norm_sq_eq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (mulL2 (m n) (hm n) f) (mulL2 m₀ hm₀ f),
      mulL2_coeFn (m n) (hm n) f, mulL2_coeFn m₀ hm₀ f] with x hsub hx hx₀
    simp only [F, hsub, Pi.sub_apply, hx, hx₀, sub_mul]
  have hSq : Tendsto (fun n ↦ ‖mulL2 (m n) (hm n) f - mulL2 m₀ hm₀ f‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [hnorm, integral_zero] using hInt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsqrt

theorem norm_regularizedTailSymbol_le_two {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (x : ℝ) :
    ‖regularizedTailSymbol α ε x‖ ≤ 2 := by
  have hcut := norm_tail_cutoff_le_two hα
    (show (0 : ℝ) ∈ Set.Icc (-Real.pi / 4) 0 from ⟨by linarith [Real.pi_pos], le_rfl⟩) x
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hcut
  have hdamp : ‖Complex.exp (-((ε : ℂ) + 2 * Complex.I) * Complex.exp (2 * (x : ℂ)))‖ ≤ 1 := by
    rw [neg_mul, Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re]
    have hre := tail_damping_re ε x 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, sub_zero] at hre
    rw [hre]
    exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le hε)
  unfold regularizedTailSymbol analyticTailSymbol
  rw [norm_mul]
  simpa only [mul_one] using mul_le_mul hcut hdamp (norm_nonneg _) (show (0 : ℝ) ≤ 2 by norm_num)

theorem continuous_regularizedTailSymbol (α ε : ℝ) : Continuous (regularizedTailSymbol α ε) := by
  unfold regularizedTailSymbol analyticTailSymbol
  fun_prop

theorem memLp_regularizedTailSymbol {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) :
    MemLp (regularizedTailSymbol α ε) ∞ volume :=
  memLp_top_of_bound (continuous_regularizedTailSymbol α ε).aestronglyMeasurable 2
    (.of_forall fun x ↦ norm_regularizedTailSymbol_le_two hα hε x)

/-- Multiplication by the regularized symbol. The case `ε=0` is allowed. -/
def regularizedTailMultiplier (α ε : ℝ) (hα : 0 ≤ α) (hε : 0 ≤ ε) : LogH →L[ℂ] LogH :=
  mulL2 (regularizedTailSymbol α ε) (memLp_regularizedTailSymbol hα hε)

def tailMultiplier (α : ℝ) (hα : 0 ≤ α) : LogH →L[ℂ] LogH :=
  regularizedTailMultiplier α 0 hα le_rfl

def regularization (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem regularization_pos (n : ℕ) : 0 < regularization n := by
  unfold regularization
  positivity

theorem tendsto_regularization : Tendsto regularization atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_regularizedTailMultiplier (α : ℝ) (hα : 0 ≤ α) (f : LogH) :
    Tendsto (fun n ↦ regularizedTailMultiplier α (regularization n) hα (regularization_pos n).le f)
      atTop (𝓝 (tailMultiplier α hα f)) := by
  refine tendsto_mulL2_of_ae_tendsto
    (fun n ↦ regularizedTailSymbol α (regularization n)) (regularizedTailSymbol α 0)
    (fun n ↦ memLp_regularizedTailSymbol hα (regularization_pos n).le)
    (memLp_regularizedTailSymbol hα le_rfl) (C := 2) (by norm_num)
    (fun n ↦ .of_forall fun x ↦ norm_regularizedTailSymbol_le_two hα (regularization_pos n).le x)
    (.of_forall fun x ↦ norm_regularizedTailSymbol_le_two hα le_rfl x) ?_ f
  apply Eventually.of_forall
  intro x
  have hc : Continuous (fun ε : ℝ ↦ regularizedTailSymbol α ε x) := by
    unfold regularizedTailSymbol analyticTailSymbol
    fun_prop
  exact hc.continuousAt.tendsto.comp tendsto_regularization

/-- A uniform operator-norm bound passes to a strong limit. -/
theorem norm_le_of_strong_limit
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : ℕ → E →L[ℂ] F) (T₀ : E →L[ℂ] F) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, ‖T n‖ ≤ C)
    (hlim : ∀ f, Tendsto (fun n ↦ T n f) atTop (𝓝 (T₀ f))) :
    ‖T₀‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  exact le_of_tendsto (hlim f).norm (.of_forall fun n ↦
    (ContinuousLinearMap.le_opNorm (T n) f).trans
      (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _)))

end BrackenMelloy
