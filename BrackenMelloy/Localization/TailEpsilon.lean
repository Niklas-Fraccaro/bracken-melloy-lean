module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # The explicit vanishing tail-localization error -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace BrackenMelloy

/-- Error obtained with the weight itself as the localization multiplier,
and with the parameter choice `α=1/M`. -/
def tailEpsilon (M : ℝ) : ℝ :=
  (1 + 2 / M) / (1 - Real.exp (-M)) ^ 2 - 1

theorem tailEpsilon_den_pos {M : ℝ} (hM : 0 < M) : 0 < 1 - Real.exp (-M) := by
  apply sub_pos.mpr
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hM)

theorem tailEpsilon_nonneg {M : ℝ} (hM : 0 < M) : 0 ≤ tailEpsilon M := by
  have hd := tailEpsilon_den_pos hM
  have hdle : 1 - Real.exp (-M) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
  have hsq : (1 - Real.exp (-M)) ^ 2 ≤ 1 := by
    nlinarith
  have hnum : 1 ≤ 1 + 2 / M :=
    le_add_of_nonneg_right (div_nonneg (by norm_num) hM.le)
  unfold tailEpsilon
  apply sub_nonneg.mpr
  exact (le_div_iff₀ (sq_pos_of_pos hd)).mpr (by simpa using hsq.trans hnum)

theorem tendsto_tailEpsilon : Tendsto tailEpsilon atTop (𝓝 0) := by
  have hnum : Tendsto (fun M : ℝ ↦ 1 + 2 / M) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul (2 : ℝ))
  have hden : Tendsto (fun M : ℝ ↦ (1 - Real.exp (-M)) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      Real.tendsto_exp_neg_atTop_nhds_zero).pow 2
  have hquot := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  change Tendsto (fun M : ℝ ↦ (1 + 2 / M) / (1 - Real.exp (-M)) ^ 2 - 1) atTop (𝓝 0)
  simpa only [Pi.div_apply, div_one, sub_self] using hquot.sub (tendsto_const_nhds (x := (1 : ℝ)))

theorem tailEpsilon_parameter_choice {M : ℝ} (hM : 0 < M) :
    (1 + 2 * (1 / M)) / (1 - Real.exp (-(1 / M) * M ^ 2)) ^ 2 - 1 = tailEpsilon M := by
  have he : -(1 / M) * M ^ 2 = -M := by field_simp
  rw [he]
  simp only [tailEpsilon, mul_one_div]

/-- A positive, diverging sequence of spatial cutoff radii. -/
def tailRadius (n : ℕ) : ℝ := (n : ℝ) + 1

theorem tailRadius_pos (n : ℕ) : 0 < tailRadius n := by
  unfold tailRadius
  positivity

theorem tendsto_tailRadius : Tendsto tailRadius atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

def tailEpsilonSeq (n : ℕ) : ℝ := tailEpsilon (tailRadius n)

theorem tailEpsilonSeq_nonneg (n : ℕ) : 0 ≤ tailEpsilonSeq n :=
  tailEpsilon_nonneg (tailRadius_pos n)

theorem tendsto_tailEpsilonSeq : Tendsto tailEpsilonSeq atTop (𝓝 0) :=
  tendsto_tailEpsilon.comp tendsto_tailRadius

end BrackenMelloy
