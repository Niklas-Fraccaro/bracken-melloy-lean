module

public import BrackenMelloy.Localization.CrossFactorization
public import BrackenMelloy.Localization.TailWeight

/-! # The tail cross estimate in the paper's `P,Q` representation -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexOrder

namespace BrackenMelloy

theorem regularizedTailSymbol_zero (α x : ℝ) :
    regularizedTailSymbol α 0 x =
      star (phase x) * (tailWeightSymbol α x : ℂ) * star (phase x) := by
  have hexp : Complex.exp (2 * (x : ℂ)) = (Real.exp (2 * x) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  have hcut : (tailWeightSymbol α x : ℂ) =
      1 - Complex.exp (-(α : ℂ) * (Real.exp (2 * x) : ℂ)) := by
    simp only [tailWeightSymbol, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  have hphase : star (phase x) = Complex.exp (-(Real.exp (2 * x) : ℂ) * Complex.I) := by
    change (starRingEnd ℂ) (Complex.exp ((Real.exp (2 * x) : ℂ) * Complex.I)) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    ring
  have hdouble : star (phase x) * star (phase x) =
      Complex.exp (-(2 * Complex.I) * (Real.exp (2 * x) : ℂ)) := by
    rw [hphase, ← Complex.exp_add]
    congr 1
    ring
  simp only [regularizedTailSymbol, analyticTailSymbol, Complex.ofReal_zero, zero_add, hexp]
  rw [← hcut, ← hdouble]
  ring

theorem tailMultiplier_eq_phase_tailWeight (α : ℝ) (hα : 0 ≤ α) :
    tailMultiplier α hα = star phaseOperator * tailWeight α hα * star phaseOperator := by
  unfold tailMultiplier regularizedTailMultiplier phaseOperator tailWeight
  rw [star_mulL2, ← mulL2_mul, ← mulL2_mul]
  apply mulL2_congr
  exact .of_forall fun x ↦ regularizedTailSymbol_zero α x

/-- Positive algebraic square root of the paper's operator `P`. -/
def logPRoot : LogH →L[ℂ] LogH := phaseOperator * aRootMultiplier * star phaseOperator

/-- Positive algebraic square root of the paper's operator `Q`. -/
def logQRoot : LogH →L[ℂ] LogH := star phaseOperator * bRootMultiplier * phaseOperator

theorem logPRoot_nonneg : 0 ≤ logPRoot :=
  star_right_conjugate_nonneg aRootMultiplier_nonneg phaseOperator

theorem logQRoot_nonneg : 0 ≤ logQRoot :=
  star_left_conjugate_nonneg bRootMultiplier_nonneg phaseOperator

theorem logPRoot_mul_self : logPRoot * logPRoot = logP := by
  simp only [logPRoot, logP, mul_assoc,
    ← mul_assoc (star phaseOperator) phaseOperator,
    Unitary.star_mul_self_of_mem phaseOperator_mem_unitary, one_mul,
    ← mul_assoc aRootMultiplier aRootMultiplier, aRootMultiplier_mul_self]

theorem logQRoot_mul_self : logQRoot * logQRoot = logQ := by
  simp only [logQRoot, logQ, mul_assoc,
    ← mul_assoc phaseOperator (star phaseOperator),
    Unitary.mul_star_self_of_mem phaseOperator_mem_unitary, one_mul,
    ← mul_assoc bRootMultiplier bRootMultiplier, bRootMultiplier_mul_self]

theorem norm_logPRoot_le_one : ‖logPRoot‖ ≤ 1 := by
  rw [logPRoot, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem phaseOperator_mem_unitary),
    CStarRing.norm_mem_unitary_mul _ phaseOperator_mem_unitary]
  exact norm_aRootMultiplier_le_one

theorem norm_logQRoot_le_one : ‖logQRoot‖ ≤ 1 := by
  rw [logQRoot, CStarRing.norm_mul_mem_unitary _ phaseOperator_mem_unitary,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem phaseOperator_mem_unitary)]
  exact norm_bRootMultiplier_le_one

theorem logPRoot_tailWeight_logQRoot (α : ℝ) (hα : 0 ≤ α) :
    logPRoot * tailWeight α hα * logQRoot =
      phaseOperator * tailCrossOperator α hα * phaseOperator := by
  rw [logPRoot, logQRoot, tailCrossOperator, tailMultiplier_eq_phase_tailWeight]
  simp only [mul_assoc]

/-- The actual square-root cross estimate underlying tail localization. -/
theorem norm_logPRoot_tailWeight_logQRoot_le (α : ℝ) (hα : 0 ≤ α) :
    ‖logPRoot * tailWeight α hα * logQRoot‖ ≤ α / 2 := by
  rw [logPRoot_tailWeight_logQRoot, CStarRing.norm_mul_mem_unitary _ phaseOperator_mem_unitary,
    CStarRing.norm_mem_unitary_mul _ phaseOperator_mem_unitary]
  exact norm_tailCrossOperator_le α hα

theorem logP_tailWeight_logQ (α : ℝ) (hα : 0 ≤ α) :
    logP * tailWeight α hα * logQ =
      phaseOperator * (aFourier * tailMultiplier α hα * bFourier) * phaseOperator := by
  rw [logP, logQ, tailMultiplier_eq_phase_tailWeight]
  simp only [mul_assoc]

/-- The estimate needed for the negative spectral interval. -/
theorem norm_logQ_tailWeight_logP_le (α : ℝ) (hα : 0 ≤ α) :
    ‖logQ * tailWeight α hα * logP‖ ≤ α / 2 := by
  have hP : IsSelfAdjoint logP := IsSelfAdjoint.of_nonneg logP_nonneg
  have hQ : IsSelfAdjoint logQ := IsSelfAdjoint.of_nonneg logQ_nonneg
  have hstar : star (logP * tailWeight α hα * logQ) = logQ * tailWeight α hα * logP := by
    simp only [star_mul, hP.star_eq, hQ.star_eq, (tailWeight_isSelfAdjoint hα).star_eq, mul_assoc]
  rw [← hstar, norm_star (logP * tailWeight α hα * logQ), logP_tailWeight_logQ,
    CStarRing.norm_mul_mem_unitary _ phaseOperator_mem_unitary,
    CStarRing.norm_mem_unitary_mul _ phaseOperator_mem_unitary]
  exact norm_aFourier_tailMultiplier_bFourier_le α hα

end BrackenMelloy
