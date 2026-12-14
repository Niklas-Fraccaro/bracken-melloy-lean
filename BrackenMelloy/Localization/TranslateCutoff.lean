module

public import BrackenMelloy.Operator.Translations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Vanishing cutoffs on translated L² functions -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace BrackenMelloy

lemma norm_mulL2_translate_sq (m : ℝ → ℂ) (hm : MemLp m ∞ volume)
    (r : ℝ) (f : LogH) :
    ‖mulL2 m hm (translateL2 r f)‖ ^ 2 =
      ∫ x : ℝ, ‖m (x + r)‖ ^ 2 * ‖f x‖ ^ 2 := by
  rw [Analysis.L2_norm_sq_eq]
  calc
    _ = ∫ x : ℝ, ‖m x‖ ^ 2 * ‖f (x - r)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [mulL2_coeFn m hm (translateL2 r f), translateL2_coeFn r f] with x hm hf
      simp only [hm, hf, norm_mul, mul_pow]
    _ = ∫ x : ℝ, ‖m (x + r)‖ ^ 2 * ‖f x‖ ^ 2 := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x : ℝ => ‖m x‖ ^ 2 * ‖f (x - r)‖ ^ 2) r).symm

/-- A bounded continuous scalar cutoff which vanishes at positive infinity
annihilates every fixed L² function translated to the right. -/
theorem tendsto_mulL2_translate_zero (m : ℝ → ℂ)
    (hm : Continuous m) (hbound : ∀ x : ℝ, ‖m x‖ ≤ 1)
    (hlim : Tendsto m atTop (𝓝 0))
    (hLp : MemLp m ∞ volume) (f : LogH) :
    Tendsto (fun r : ℝ => ‖mulL2 m hLp (translateL2 r f)‖) atTop (𝓝 0) := by
  have hi : Integrable (fun x : ℝ => ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hsq : Tendsto (fun r : ℝ => ‖mulL2 m hLp (translateL2 r f)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_mulL2_translate_sq]
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := (atTop : Filter ℝ))
      (F := fun r x : ℝ => ‖m (x + r)‖ ^ 2 * ‖f x‖ ^ 2)
      (f := fun _ : ℝ => (0 : ℝ)) (fun x : ℝ => ‖f x‖ ^ 2) ?_ ?_ hi ?_
    · simpa using hdom
    · apply Filter.Eventually.of_forall
      intro r
      exact ((hm.comp (continuous_id.add_const r)).aestronglyMeasurable.norm.pow 2).mul
        ((Lp.aestronglyMeasurable f).norm.pow 2)
    · apply Filter.Eventually.of_forall
      intro r
      apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hn := pow_le_pow_left₀ (norm_nonneg _) (hbound (x + r)) 2
      nlinarith [sq_nonneg ‖f x‖]
    · apply Filter.Eventually.of_forall
      intro x
      have ht : Tendsto (fun r : ℝ => m (x + r)) atTop (𝓝 0) :=
        hlim.comp (tendsto_atTop_add_const_left _ x tendsto_id)
      simpa using (ht.norm.pow 2).mul_const (‖f x‖ ^ 2)
  have h := hsq.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h

end BrackenMelloy
