module

public import BrackenMelloy.Localization.TailCross
public import BrackenMelloy.Localization.QuadraticEstimate
public import BrackenMelloy.Localization.LocalCompactness
public import BrackenMelloy.Localization.TailEpsilon
public import BrackenMelloy.Operator.Definition

/-! # Hard tail compression from the smooth localization estimate -/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology ENNReal ComplexOrder

namespace BrackenMelloy

lemma tailWeightSymbol_sq (α x : ℝ) :
    tailWeightSymbol α x ^ 2 = 2 * tailWeightSymbol α x - tailWeightSymbol (2 * α) x := by
  have he : Real.exp (-(2 * α) * Real.exp (2 * x)) =
      Real.exp (-α * Real.exp (2 * x)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [tailWeightSymbol, he]
  ring

lemma tailWeight_mul_self (α : ℝ) (hα : 0 ≤ α) :
    tailWeight α hα * tailWeight α hα =
      tailWeight α hα + tailWeight α hα - tailWeight (2 * α) (by positivity) := by
  unfold tailWeight
  rw [← mulL2_mul, ← mulL2_add, ← mulL2_sub]
  apply mulL2_congr
  exact .of_forall fun x => by
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
    have h := tailWeightSymbol_sq α x
    have hC : (tailWeightSymbol α x : ℂ) ^ 2 =
        2 * (tailWeightSymbol α x : ℂ) - (tailWeightSymbol (2 * α) x : ℂ) := by
      exact_mod_cast h
    linear_combination hC

lemma norm_logPRoot_tailWeight_sq_logQRoot_le (α : ℝ) (hα : 0 ≤ α) :
    ‖logPRoot * (tailWeight α hα * tailWeight α hα) * logQRoot‖ ≤ 2 * α := by
  rw [tailWeight_mul_self, mul_sub, mul_add, sub_mul, add_mul]
  have h₁ := norm_logPRoot_tailWeight_logQRoot_le α hα
  have h₂ := norm_logPRoot_tailWeight_logQRoot_le (2 * α) (by positivity)
  calc
    _ ≤ ‖logPRoot * tailWeight α hα * logQRoot +
        logPRoot * tailWeight α hα * logQRoot‖ +
        ‖logPRoot * tailWeight (2 * α) (by positivity) * logQRoot‖ := norm_sub_le _ _
    _ ≤ (‖logPRoot * tailWeight α hα * logQRoot‖ +
        ‖logPRoot * tailWeight α hα * logQRoot‖) +
        ‖logPRoot * tailWeight (2 * α) (by positivity) * logQRoot‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 2 * α := by linarith

theorem norm_sq_logRoots_tailWeight_le (α : ℝ) (hα : 0 ≤ α) (u : LogH) :
    ‖logPRoot (tailWeight α hα u)‖ ^ 2 + ‖logQRoot (tailWeight α hα u)‖ ^ 2 ≤
      (1 + 2 * α) * ‖u‖ ^ 2 := by
  apply norm_sq_sum_le_of_mixed_product (logPRoot * tailWeight α hα)
    (logQRoot * tailWeight α hα) (by positivity)
  · exact (norm_mul_le _ _).trans (by
      nlinarith [norm_logPRoot_le_one, norm_tailWeight_le_one hα,
        norm_nonneg logPRoot, norm_nonneg (tailWeight α hα)])
  · exact (norm_mul_le _ _).trans (by
      nlinarith [norm_logQRoot_le_one, norm_tailWeight_le_one hα,
        norm_nonneg logQRoot, norm_nonneg (tailWeight α hα)])
  · rw [star_mul, (tailWeight_isSelfAdjoint hα).star_eq,
      (IsSelfAdjoint.of_nonneg logQRoot_nonneg).star_eq]
    convert norm_logPRoot_tailWeight_sq_logQRoot_le α hα using 1; simp only [mul_assoc]

lemma logOperator_quadratic_eq (g : LogH) :
    logOperator.reApplyInnerSelf g = ‖logPRoot g‖ ^ 2 + ‖logQRoot g‖ ^ 2 - ‖g‖ ^ 2 := by
  have hP : inner ℂ (logP g) g = inner ℂ (logPRoot g) (logPRoot g) := by
    rw [← logPRoot_mul_self]
    exact (IsSelfAdjoint.of_nonneg logPRoot_nonneg).isSymmetric _ _
  have hQ : inner ℂ (logQ g) g = inner ℂ (logQRoot g) (logQRoot g) := by
    rw [← logQRoot_mul_self]
    exact (IsSelfAdjoint.of_nonneg logQRoot_nonneg).isSymmetric _ _
  change RCLike.re (inner ℂ (logP g + logQ g - g) g) = _
  simp only [inner_sub_left, inner_add_left, hP, hQ, map_sub, map_add, inner_self_eq_norm_sq]

lemma tailWeightSymbol_lower {α M x : ℝ} (hα : 0 ≤ α) (hM : 0 < M)
    (hx : M ≤ Real.exp x) :
    1 - Real.exp (-α * M ^ 2) ≤ tailWeightSymbol α x := by
  have hexp : Real.exp (2 * x) = Real.exp x ^ 2 := by
    rw [two_mul, Real.exp_add, pow_two]
  unfold tailWeightSymbol
  apply sub_le_sub_left
  apply Real.exp_le_exp.mpr
  rw [hexp]
  have hs := pow_le_pow_left₀ hM.le hx 2
  nlinarith

lemma tailWeight_lower_pos {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    0 < 1 - Real.exp (-α * M ^ 2) := by
  apply sub_pos.mpr
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hα) (sq_pos_of_pos hM))

/-- Inverse weight restricted to the hard tail. -/
def tailInverseSymbol (α M : ℝ) : ℝ → ℂ :=
  (Real.exp ⁻¹' Ici M).indicator (fun x => (tailWeightSymbol α x : ℂ)⁻¹)

lemma measurable_tailInverseSymbol (α M : ℝ) : Measurable (tailInverseSymbol α M) := by
  apply Measurable.indicator _ (measurableSet_Ici.preimage Real.measurable_exp)
  exact ((continuous_tailWeightSymbol α).ofReal.measurable).inv

lemma norm_tailInverseSymbol_le {α M : ℝ} (hα : 0 < α) (hM : 0 < M) (x : ℝ) :
    ‖tailInverseSymbol α M x‖ ≤ (1 - Real.exp (-α * M ^ 2))⁻¹ := by
  by_cases hx : M ≤ Real.exp x
  · rw [tailInverseSymbol, indicator_of_mem hx, norm_inv,
      Complex.norm_of_nonneg (tailWeightSymbol_nonneg hα.le x)]
    exact inv_anti₀ (tailWeight_lower_pos hα hM) (tailWeightSymbol_lower hα.le hM hx)
  · rw [tailInverseSymbol, indicator_of_notMem hx, norm_zero]
    exact inv_nonneg.mpr (tailWeight_lower_pos hα hM).le

lemma memLp_tailInverseSymbol {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    MemLp (tailInverseSymbol α M) ∞ volume :=
  memLp_top_of_bound (measurable_tailInverseSymbol α M).aestronglyMeasurable
    (1 - Real.exp (-α * M ^ 2))⁻¹ (.of_forall (norm_tailInverseSymbol_le hα hM))

def tailInverse (α M : ℝ) (hα : 0 < α) (hM : 0 < M) : LogH →L[ℂ] LogH :=
  mulL2 (tailInverseSymbol α M) (memLp_tailInverseSymbol hα hM)

lemma norm_tailInverse_le {α M : ℝ} (hα : 0 < α) (hM : 0 < M) :
    ‖tailInverse α M hα hM‖ ≤ (1 - Real.exp (-α * M ^ 2))⁻¹ := by
  apply mulL2_norm_le _ _ (inv_nonneg.mpr (tailWeight_lower_pos hα hM).le)
  exact .of_forall (norm_tailInverseSymbol_le hα hM)

theorem tailWeight_tailInverse_eq {α M : ℝ} (hα : 0 < α) (hM : 0 < M) (g : LogH)
    (hg : ∀ᵐ x ∂volume, Real.exp x < M → g x = 0) :
    tailWeight α hα.le (tailInverse α M hα hM g) = g := by
  apply Lp.ext
  filter_upwards [mulL2_coeFn _ (memLp_tailWeightSymbol hα.le) (tailInverse α M hα hM g),
    mulL2_coeFn _ (memLp_tailInverseSymbol hα hM) g, hg] with x hW hInv htail
  change (tailWeight α hα.le (tailInverse α M hα hM g)) x = _ at hW
  change (tailInverse α M hα hM g) x = _ at hInv
  rw [hW, hInv]
  by_cases hx : M ≤ Real.exp x
  · have hpos : 0 < tailWeightSymbol α x :=
      (tailWeight_lower_pos hα hM).trans_le (tailWeightSymbol_lower hα.le hM hx)
    have hne : (tailWeightSymbol α x : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    simp only [tailInverseSymbol, indicator_of_mem (show x ∈ Real.exp ⁻¹' Ici M from hx),
      ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · simp only [tailInverseSymbol, indicator_of_notMem (show x ∉ Real.exp ⁻¹' Ici M from hx), mul_zero,
      htail (lt_of_not_ge hx)]

/-- The hard-tail quadratic estimate with arbitrary positive weight
parameter and spatial radius. -/
theorem logOperator_form_le_on_hardTail {α M : ℝ} (hα : 0 < α) (hM : 0 < M)
    (g : LogH) (hg : ∀ᵐ x ∂volume, Real.exp x < M → g x = 0) :
    logOperator.reApplyInnerSelf g ≤
      ((1 + 2 * α) / (1 - Real.exp (-α * M ^ 2)) ^ 2 - 1) * ‖g‖ ^ 2 := by
  let u := tailInverse α M hα hM g
  have hnorm : ‖u‖ ≤ (1 - Real.exp (-α * M ^ 2))⁻¹ * ‖g‖ :=
    ((tailInverse α M hα hM).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right (norm_tailInverse_le hα hM) (norm_nonneg g))
  have hnormsq := pow_le_pow_left₀ (norm_nonneg u) hnorm 2
  have hsum := norm_sq_logRoots_tailWeight_le α hα.le u
  change ‖logPRoot (tailWeight α hα.le (tailInverse α M hα hM g))‖ ^ 2 +
    ‖logQRoot (tailWeight α hα.le (tailInverse α M hα hM g))‖ ^ 2 ≤ _ at hsum
  rw [tailWeight_tailInverse_eq hα hM g hg] at hsum
  rw [logOperator_quadratic_eq]
  calc
    _ ≤ (1 + 2 * α) * ‖u‖ ^ 2 - ‖g‖ ^ 2 := sub_le_sub_right hsum _
    _ ≤ (1 + 2 * α) * ((1 - Real.exp (-α * M ^ 2))⁻¹ * ‖g‖) ^ 2 - ‖g‖ ^ 2 := by
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hnormsq (by positivity)) _
    _ = _ := by rw [mul_pow, inv_pow]; ring

lemma spatialTail_coeFn (M : ℝ) (f : H) :
    (((1 : H →L[ℂ] H) - spatialCutoff M) f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      (Ioo (0 : ℝ) M)ᶜ.indicator f := by
  change ((f - spatialCutoff M f : H) : ℝ → ℂ) =ᵐ[halfLineMeasure] _
  filter_upwards [Lp.coeFn_sub f (spatialCutoff M f), spatialCutoff_coeFn M f] with p hp hcut
  rw [hp, Pi.sub_apply, hcut]
  by_cases hpm : p ∈ Ioo (0 : ℝ) M <;> simp [hpm]

lemma norm_spatialTail_apply_le (M : ℝ) (f : H) :
    ‖((1 : H →L[ℂ] H) - spatialCutoff M) f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [spatialTail_coeFn M f] with p hp
  rw [hp]
  by_cases hpm : p ∈ Ioo (0 : ℝ) M <;> simp [hpm]

lemma logCoordinates_spatialTail_supported (M : ℝ) (f : H) :
    ∀ᵐ x ∂volume, Real.exp x < M →
      logCoordinates (((1 : H →L[ℂ] H) - spatialCutoff M) f) x = 0 := by
  filter_upwards [logCoordinates_coeFn (((1 : H →L[ℂ] H) - spatialCutoff M) f),
    quasiMeasurePreserving_exp.ae_eq_comp (spatialTail_coeFn M f)] with x hx htail
  intro hless
  rw [hx]
  dsimp only [Function.comp_apply] at htail
  rw [htail]
  have hmem : Real.exp x ∈ Ioo (0 : ℝ) M := ⟨Real.exp_pos x, hless⟩
  simp only [indicator_of_notMem
    (show Real.exp x ∉ (Ioo (0 : ℝ) M)ᶜ from fun hnot => hnot hmem), mul_zero]

lemma tailCompression_quadratic_eq (B : H →L[ℂ] H) (M : ℝ) (f : H) :
    (tailCompression B M).reApplyInnerSelf f =
      B.reApplyInnerSelf (((1 : H →L[ℂ] H) - spatialCutoff M) f) := by
  let F : H →L[ℂ] H := 1 - spatialCutoff M
  have hF : IsSelfAdjoint F := IsSelfAdjoint.sub (R := H →L[ℂ] H)
    (IsSelfAdjoint.one _) (spatialCutoff_isSelfAdjoint M)
  change RCLike.re (inner ℂ (F (B (F f))) f) = RCLike.re (inner ℂ (B (F f)) (F f))
  exact congrArg RCLike.re (hF.isSymmetric (B (F f)) f)

lemma backflowOperator_quadratic_log (f : H) :
    backflowOperator.reApplyInnerSelf f = logOperator.reApplyInnerSelf (logCoordinates f) := by
  have h := logCoordinates.inner_map_map (backflowOperator f) f
  rw [logCoordinates_backflowOperator] at h
  exact congrArg RCLike.re h.symm

theorem tailCompression_backflowOperator_form_le (M : ℝ) (hM : 0 < M) (f : H) :
    (tailCompression backflowOperator M).reApplyInnerSelf f ≤ tailEpsilon M * ‖f‖ ^ 2 := by
  have hform := logOperator_form_le_on_hardTail (one_div_pos.mpr hM) hM
    (logCoordinates (((1 : H →L[ℂ] H) - spatialCutoff M) f))
    (logCoordinates_spatialTail_supported M f)
  rw [tailEpsilon_parameter_choice hM, logCoordinates.norm_map] at hform
  rw [tailCompression_quadratic_eq, backflowOperator_quadratic_log]
  exact hform.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_spatialTail_apply_le M f) 2)
    (tailEpsilon_nonneg hM))

/-- The hard tail compressions are asymptotically nonpositive, with the
explicit error proved in `TailEpsilon`. -/
theorem tailCompression_backflowOperator_le (M : ℝ) (hM : 0 < M) :
    tailCompression backflowOperator M ≤ tailEpsilon M • (1 : H →L[ℂ] H) := by
  apply ContinuousLinearMap.le_def.mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨?_, ?_⟩
  · have hscalar : IsSelfAdjoint (tailEpsilon M • (1 : H →L[ℂ] H)) := by
      apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      intro v w
      change inner ℂ ((tailEpsilon M : ℂ) • v) w = inner ℂ v ((tailEpsilon M : ℂ) • w)
      rw [inner_smul_left, inner_smul_right, conj_ofReal]
    exact IsSelfAdjoint.sub (R := H →L[ℂ] H) hscalar
      (tailCompression_isSelfAdjoint backflowOperator_isSelfAdjoint M)
  · intro f
    change 0 ≤ (inner ℂ ((tailEpsilon M : ℂ) • f -
      tailCompression backflowOperator M f) f).re
    simp only [inner_sub_left, inner_smul_left, conj_ofReal, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, ← ofReal_mul, sub_re, ofReal_re]
    exact sub_nonneg.mpr (tailCompression_backflowOperator_form_le M hM f)

end BrackenMelloy
