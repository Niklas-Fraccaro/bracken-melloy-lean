module

public import BrackenMelloy.Operator.Multipliers
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Bounded factors for the tail contour shift

The contour shift in §2.2 admits an operator-norm proof that avoids the
Hilbert–Schmidt integral in (2.6). In mathlib's Fourier normalization, put
`m₁(t) = sqrt(a(t)) exp(-π²t/2)` and
`m₂(t) = sqrt(b(t)) exp(π²t/2)`.
Both symbols are contractions. The shifted multiplication symbol is bounded
by `α/2`, uniformly in the regularization parameter.

This file proves these concrete estimates and the pointwise analytic-shift
identity. The Fourier contour deformation itself is a separate theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Topology ENNReal

namespace BrackenMelloy

theorem aSymbol_le_exp (t : ℝ) : aSymbol t ≤ Real.exp (4 * Real.pi ^ 2 * t) := by
  have h := one_div_le_one_div_of_le (Real.exp_pos (-4 * Real.pi ^ 2 * t))
    (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num))
  simpa [aSymbol, one_div, ← Real.exp_neg, neg_mul] using h

theorem bSymbol_eq_aSymbol_neg (t : ℝ) : bSymbol t = aSymbol (-t) := by
  have hpos : 0 < 1 + Real.exp (-4 * Real.pi ^ 2 * t) := by positivity
  unfold bSymbol aSymbol
  rw [show -4 * Real.pi ^ 2 * -t = -(-4 * Real.pi ^ 2 * t) by ring, Real.exp_neg]
  field_simp
  ring

/-- The left Fourier factor after shifting by `-iπ/4`. -/
def leftShiftSymbol (t : ℝ) : ℝ :=
  Real.sqrt (aSymbol t) * Real.exp (-(Real.pi ^ 2 * t / 2))

/-- The right Fourier factor after shifting by `-iπ/4`. -/
def rightShiftSymbol (t : ℝ) : ℝ :=
  Real.sqrt (bSymbol t) * Real.exp (Real.pi ^ 2 * t / 2)

theorem leftShiftSymbol_nonneg (t : ℝ) : 0 ≤ leftShiftSymbol t := by
  unfold leftShiftSymbol
  positivity

theorem leftShiftSymbol_le_one (t : ℝ) : leftShiftSymbol t ≤ 1 := by
  have hsmall : aSymbol t ≤ Real.exp (Real.pi ^ 2 * t) := by
    by_cases ht : 0 ≤ t
    · exact (aSymbol_le_one t).trans (Real.one_le_exp_iff.mpr (mul_nonneg (sq_nonneg _) ht))
    · refine (aSymbol_le_exp t).trans (Real.exp_le_exp.mpr ?_)
      have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Real.pi) (le_of_not_ge ht)
      nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsmall
  rw [← Real.exp_half] at hsqrt
  calc
    leftShiftSymbol t ≤ Real.exp (Real.pi ^ 2 * t / 2) *
        Real.exp (-(Real.pi ^ 2 * t / 2)) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem rightShiftSymbol_eq_left_neg (t : ℝ) : rightShiftSymbol t = leftShiftSymbol (-t) := by
  simp only [rightShiftSymbol, leftShiftSymbol, bSymbol_eq_aSymbol_neg]
  congr 2
  ring

theorem rightShiftSymbol_nonneg (t : ℝ) : 0 ≤ rightShiftSymbol t := by
  rw [rightShiftSymbol_eq_left_neg]
  exact leftShiftSymbol_nonneg _

theorem rightShiftSymbol_le_one (t : ℝ) : rightShiftSymbol t ≤ 1 := by
  rw [rightShiftSymbol_eq_left_neg]
  exact leftShiftSymbol_le_one _

@[fun_prop] theorem continuous_leftShiftSymbol : Continuous leftShiftSymbol := by
  unfold leftShiftSymbol
  fun_prop

@[fun_prop] theorem continuous_rightShiftSymbol : Continuous rightShiftSymbol := by
  unfold rightShiftSymbol
  fun_prop

theorem memLp_leftShiftSymbol : MemLp (fun t ↦ (leftShiftSymbol t : ℂ)) ∞ volume := by
  apply memLp_top_of_bound continuous_leftShiftSymbol.ofReal.aestronglyMeasurable 1
  exact .of_forall fun t ↦ by
    simpa [abs_of_nonneg (leftShiftSymbol_nonneg t)] using leftShiftSymbol_le_one t

theorem memLp_rightShiftSymbol : MemLp (fun t ↦ (rightShiftSymbol t : ℂ)) ∞ volume := by
  apply memLp_top_of_bound continuous_rightShiftSymbol.ofReal.aestronglyMeasurable 1
  exact .of_forall fun t ↦ by
    simpa [abs_of_nonneg (rightShiftSymbol_nonneg t)] using rightShiftSymbol_le_one t

/-- The entire multiplier before the contour shift; `ε>0` provides decay. -/
def analyticTailSymbol (α ε : ℝ) (z : ℂ) : ℂ :=
  (1 - Complex.exp (-(α : ℂ) * Complex.exp (2 * z))) *
    Complex.exp (-((ε : ℂ) + 2 * Complex.I) * Complex.exp (2 * z))

/-- The shifted boundary value on `Im z = -π/4`. -/
def shiftedTailSymbol (α ε x : ℝ) : ℂ :=
  (1 - Complex.exp (Complex.I * (α * Real.exp (2 * x) : ℝ))) *
    Complex.exp (-(2 - (ε : ℂ) * Complex.I) * (Real.exp (2 * x) : ℂ))

theorem differentiable_analyticTailSymbol (α ε : ℝ) :
    Differentiable ℂ (analyticTailSymbol α ε) := by
  unfold analyticTailSymbol
  fun_prop

theorem analyticTailSymbol_shift (α ε x : ℝ) :
    analyticTailSymbol α ε ((x : ℂ) - (Real.pi : ℂ) / 4 * Complex.I) =
      shiftedTailSymbol α ε x := by
  have hexp : Complex.exp (2 * ((x : ℂ) - (Real.pi : ℂ) / 4 * Complex.I)) =
      (Real.exp (2 * x) : ℂ) * (-Complex.I) := by
    rw [show 2 * ((x : ℂ) - (Real.pi : ℂ) / 4 * Complex.I) =
      (2 * x : ℝ) + (-(Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I, Complex.ofReal_exp]
  unfold analyticTailSymbol shiftedTailSymbol
  rw [hexp]
  congr 2
  · push_cast
    ring_nf
  · ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]

@[fun_prop] theorem continuous_shiftedTailSymbol (α ε : ℝ) :
    Continuous (shiftedTailSymbol α ε) := by
  unfold shiftedTailSymbol
  fun_prop

theorem norm_shiftedTailSymbol_le (α ε x : ℝ) (hα : 0 ≤ α) :
    ‖shiftedTailSymbol α ε x‖ ≤ α * Real.exp (2 * x) *
      Real.exp (-(2 * Real.exp (2 * x))) := by
  have hchord : ‖1 - Complex.exp (Complex.I * (α * Real.exp (2 * x) : ℝ))‖ ≤
      α * Real.exp (2 * x) := by
    simpa only [norm_sub_rev, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hα (Real.exp_pos _).le)] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := α * Real.exp (2 * x)))
  rw [shiftedTailSymbol, norm_mul, Complex.norm_exp]
  have hre : (-(2 - (ε : ℂ) * Complex.I) * (Real.exp (2 * x) : ℂ)).re =
      -(2 * Real.exp (2 * x)) := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat]
    ring
  rw [hre]
  exact mul_le_mul_of_nonneg_right hchord (Real.exp_pos _).le

/-- The crucial uniform `L∞` bound; no Hilbert–Schmidt calculation is needed. -/
theorem norm_shiftedTailSymbol_le_half (α ε x : ℝ) (hα : 0 ≤ α) :
    ‖shiftedTailSymbol α ε x‖ ≤ α / 2 := by
  have hexp : (2 * Real.exp (2 * x)) * Real.exp (-(2 * Real.exp (2 * x))) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hmul := mul_le_mul_of_nonneg_left hexp hα
  have h := norm_shiftedTailSymbol_le α ε x hα
  nlinarith

theorem memLp_shiftedTailSymbol (α ε : ℝ) (hα : 0 ≤ α) :
    MemLp (shiftedTailSymbol α ε) ∞ volume :=
  memLp_top_of_bound (continuous_shiftedTailSymbol α ε).aestronglyMeasurable
    (α / 2) (.of_forall fun x ↦ norm_shiftedTailSymbol_le_half α ε x hα)

def leftShiftMultiplier : LogH →L[ℂ] LogH :=
  fourierMultiplier (fun t ↦ (leftShiftSymbol t : ℂ)) memLp_leftShiftSymbol

def rightShiftMultiplier : LogH →L[ℂ] LogH :=
  fourierMultiplier (fun t ↦ (rightShiftSymbol t : ℂ)) memLp_rightShiftSymbol

theorem norm_leftShiftMultiplier_le_one : ‖leftShiftMultiplier‖ ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (fourierMultiplier_nonneg _ _ (.of_forall fun t ↦ by
      exact_mod_cast leftShiftSymbol_nonneg t))).mpr
  exact fourierMultiplier_le_one _ _ (.of_forall fun t ↦ by
    exact_mod_cast leftShiftSymbol_le_one t)

theorem norm_rightShiftMultiplier_le_one : ‖rightShiftMultiplier‖ ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (fourierMultiplier_nonneg _ _ (.of_forall fun t ↦ by
      exact_mod_cast rightShiftSymbol_nonneg t))).mpr
  exact fourierMultiplier_le_one _ _ (.of_forall fun t ↦ by
    exact_mod_cast rightShiftSymbol_le_one t)

/-- The bounded factorization suggested by the contour-shift identity. -/
def shiftedTailOperator (α ε : ℝ) (hα : 0 ≤ α) : LogH →L[ℂ] LogH :=
  leftShiftMultiplier *
    mulL2 (shiftedTailSymbol α ε) (memLp_shiftedTailSymbol α ε hα) *
    rightShiftMultiplier

theorem norm_shiftedTailOperator_le (α ε : ℝ) (hα : 0 ≤ α) :
    ‖shiftedTailOperator α ε hα‖ ≤ α / 2 := by
  have hm : ‖mulL2 (shiftedTailSymbol α ε) (memLp_shiftedTailSymbol α ε hα)‖ ≤ α / 2 :=
    mulL2_norm_le _ _ (by positivity)
      (.of_forall fun x ↦ norm_shiftedTailSymbol_le_half α ε x hα)
  calc
    ‖shiftedTailOperator α ε hα‖ ≤
        ‖leftShiftMultiplier‖ *
          ‖mulL2 (shiftedTailSymbol α ε) (memLp_shiftedTailSymbol α ε hα)‖ *
          ‖rightShiftMultiplier‖ := (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * (α / 2) * 1 := mul_le_mul
      (mul_le_mul norm_leftShiftMultiplier_le_one hm (norm_nonneg _) zero_le_one)
      norm_rightShiftMultiplier_le_one (norm_nonneg _) (by positivity)
    _ = α / 2 := by ring

end BrackenMelloy
