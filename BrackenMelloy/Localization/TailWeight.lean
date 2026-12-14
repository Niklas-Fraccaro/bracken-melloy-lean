module

public import BrackenMelloy.Localization.TranslateCutoff

/-! # The real tail localization weight -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal ComplexOrder

namespace BrackenMelloy

/-- The squared localization weight from the paper. -/
def tailWeightSymbol (α x : ℝ) : ℝ := 1 - Real.exp (-α * Real.exp (2 * x))

@[fun_prop] lemma continuous_tailWeightSymbol (α : ℝ) : Continuous (tailWeightSymbol α) := by
  unfold tailWeightSymbol
  fun_prop

lemma tailWeightSymbol_nonneg {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    0 ≤ tailWeightSymbol α x := by
  unfold tailWeightSymbol
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hα) (Real.exp_pos _).le))

lemma tailWeightSymbol_le_one (α x : ℝ) : tailWeightSymbol α x ≤ 1 := by
  unfold tailWeightSymbol
  exact sub_le_self _ (Real.exp_pos _).le

lemma memLp_tailWeightSymbol {α : ℝ} (hα : 0 ≤ α) :
    MemLp (fun x : ℝ => (tailWeightSymbol α x : ℂ)) ∞ volume := by
  apply memLp_top_of_bound (continuous_tailWeightSymbol α).ofReal.aestronglyMeasurable 1
  exact .of_forall fun x => by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tailWeightSymbol_nonneg hα x)]
      using tailWeightSymbol_le_one α x

def tailWeight (α : ℝ) (hα : 0 ≤ α) : LogH →L[ℂ] LogH :=
  mulL2 (fun x : ℝ => (tailWeightSymbol α x : ℂ)) (memLp_tailWeightSymbol hα)

lemma norm_tailWeight_le_one {α : ℝ} (hα : 0 ≤ α) : ‖tailWeight α hα‖ ≤ 1 := by
  apply mulL2_norm_le _ _ zero_le_one
  exact .of_forall fun x => by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tailWeightSymbol_nonneg hα x)]
      using tailWeightSymbol_le_one α x

lemma tailWeight_isSelfAdjoint {α : ℝ} (hα : 0 ≤ α) : IsSelfAdjoint (tailWeight α hα) := by
  apply mulL2_isSelfAdjoint
  exact .of_forall fun _ => Complex.conj_ofReal _

lemma tailWeight_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ tailWeight α hα := by
  apply mulL2_nonneg
  exact .of_forall fun x => by exact_mod_cast tailWeightSymbol_nonneg hα x

lemma tailWeight_le_one {α : ℝ} (hα : 0 ≤ α) : tailWeight α hα ≤ 1 := by
  apply mulL2_le_one
  exact .of_forall fun x => by exact_mod_cast tailWeightSymbol_le_one α x

lemma one_sub_tailWeight_eq {α : ℝ} (hα : 0 ≤ α) :
    1 - tailWeight α hα =
      mulL2 (fun x : ℝ => (Real.exp (-α * Real.exp (2 * x)) : ℂ))
        (memLp_top_of_bound (by fun_prop) 1 (.of_forall fun x => by
          rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hα) (Real.exp_pos _).le))) := by
  unfold tailWeight
  rw [← mulL2_one, ← mulL2_sub]
  apply mulL2_congr
  exact .of_forall fun x => by
    simp [tailWeightSymbol]

lemma tendsto_one_sub_tailWeight_translate_zero {α : ℝ} (hα : 0 < α) (f : LogH) :
    Tendsto (fun r : ℝ => ‖(1 - tailWeight α hα.le) (translateL2 r f)‖) atTop (𝓝 0) := by
  rw [one_sub_tailWeight_eq]
  apply tendsto_mulL2_translate_zero
  · fun_prop
  · intro x
    rw [Complex.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hα.le) (Real.exp_pos _).le)
  · have he : Tendsto (fun x : ℝ => α * Real.exp (2 * x)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul_atTop hα
    have hl := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he)
    simpa only [neg_mul, Complex.ofReal_zero, Function.comp_def] using Complex.continuous_ofReal.tendsto 0 |>.comp hl

lemma tailWeight_comm_phase {α : ℝ} (hα : 0 ≤ α) :
    Commute (tailWeight α hα) phaseOperator := by
  show tailWeight α hα * phaseOperator = phaseOperator * tailWeight α hα
  unfold tailWeight phaseOperator
  rw [← mulL2_mul, ← mulL2_mul]
  apply mulL2_congr
  exact .of_forall fun _ => mul_comm _ _

lemma norm_one_sub_tailWeight_phase {α : ℝ} (hα : 0 ≤ α) (f : LogH) :
    ‖(1 - tailWeight α hα) (phaseOperator f)‖ = ‖(1 - tailWeight α hα) f‖ := by
  have hcomm : Commute (1 - tailWeight α hα) phaseOperator :=
    (Commute.one_left _).sub_left (tailWeight_comm_phase hα)
  have happ := congrArg (fun T : LogH →L[ℂ] LogH => T f) hcomm.eq
  change (1 - tailWeight α hα) (phaseOperator f) = phaseOperator ((1 - tailWeight α hα) f) at happ
  rw [happ]
  exact phaseEquiv.norm_map _

end BrackenMelloy
