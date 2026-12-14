module

public import BrackenMelloy.Operator.KernelRealization
public import BrackenMelloy.PositiveTrial

/-!
# A genuine positive `L²` test vector

The polynomial test function is put into the actual half-line Hilbert space.
For every bounded operator realizing the specified kernel its quadratic form
equals the explicitly positive double integral from `PositiveTrial`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set
open scoped ComplexConjugate

namespace BrackenMelloy

/-- The value at the right endpoint does not affect the `L²` class.  Using
`Ioc` aligns the set integral directly with mathlib's interval integral. -/
def trialDensity : ℝ → ℂ :=
  (Ioc (0 : ℝ) (1 / 2)).indicator (fun p => (trialPolynomial p : ℂ))

theorem memLp_trialDensity : MemLp trialDensity 2 halfLineMeasure := by
  have hconst : MemLp ((Ioc (0 : ℝ) (1 / 2)).indicator (fun _ => (3 : ℝ)))
      2 volume :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 3
      (Or.inr measure_Ioc_lt_top.ne)
  have hm : AEStronglyMeasurable trialDensity volume := by
    exact (show Continuous (fun p : ℝ => (trialPolynomial p : ℂ)) by
      unfold trialPolynomial
      fun_prop).aestronglyMeasurable.indicator measurableSet_Ioc
  have hbound : ∀ᵐ p : ℝ ∂volume,
      ‖trialDensity p‖ ≤ (Ioc (0 : ℝ) (1 / 2)).indicator (fun _ => (3 : ℝ)) p := by
    apply Filter.Eventually.of_forall
    intro p
    by_cases hp : p ∈ Ioc (0 : ℝ) (1 / 2)
    · simp only [trialDensity, indicator_of_mem hp, norm_real, Real.norm_eq_abs]
      exact abs_trialPolynomial_le ⟨hp.1.le, hp.2⟩
    · simp only [trialDensity, indicator_of_notMem hp, norm_zero, le_refl]
  exact (hconst.mono' hm hbound).mono_measure Measure.restrict_le_self

/-- The actual test vector in the half-line Hilbert space. -/
def positiveTrialVector : H := memLp_trialDensity.toLp trialDensity

theorem positiveTrialVector_coeFn :
    (positiveTrialVector : ℝ → ℂ) =ᵐ[halfLineMeasure] trialDensity :=
  memLp_trialDensity.coeFn_toLp

lemma conj_trialDensity (p : ℝ) : conj (trialDensity p) = trialDensity p := by
  by_cases hp : p ∈ Ioc (0 : ℝ) (1 / 2)
  · simp only [trialDensity, indicator_of_mem hp, conj_ofReal]
  · simp only [trialDensity, indicator_of_notMem hp, map_zero]

/-- Multiplication by the trial density restricts an integral to its finite
support. This identity does not require separate integrability assumptions. -/
lemma integral_mul_trialDensity (F : ℝ → ℂ) :
    (∫ p : ℝ, F p * trialDensity p ∂halfLineMeasure) =
      ∫ p in (0 : ℝ)..(1 / 2 : ℝ), F p * (trialPolynomial p : ℂ) := by
  have heq : (fun p => F p * trialDensity p) =
      (Ioc (0 : ℝ) (1 / 2)).indicator (fun p => F p * (trialPolynomial p : ℂ)) := by
    funext p
    by_cases hp : p ∈ Ioc (0 : ℝ) (1 / 2)
    · simp only [trialDensity, indicator_of_mem hp]
    · simp only [trialDensity, indicator_of_notMem hp, mul_zero]
  rw [heq, integral_indicator measurableSet_Ioc]
  unfold halfLineMeasure
  rw [Measure.restrict_restrict_of_subset (show Ioc (0 : ℝ) (1 / 2) ⊆ Ioi 0 from
    fun _ hp => hp.1)]
  exact (intervalIntegral.integral_of_le (by norm_num)).symm

theorem entireKernelIntegral_positiveTrialVector (p : ℝ) :
    entireKernelIntegral positiveTrialVector (p : ℂ) =
      ((∫ q in (0 : ℝ)..(1 / 2 : ℝ), kernel p q * trialPolynomial q : ℝ) : ℂ) := by
  unfold entireKernelIntegral
  calc
    _ = ∫ q : ℝ, kernelComplex p q * trialDensity q ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards [positiveTrialVector_coeFn] with q hq
      rw [hq]
    _ = _ := by
      rw [integral_mul_trialDensity]
      simp_rw [kernelComplex_ofReal, ← ofReal_mul]
      exact intervalIntegral.integral_ofReal

theorem positiveTrialVector_inner_self :
    inner ℂ positiveTrialVector positiveTrialVector = (7 / 6 : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ p : ℝ, (trialPolynomial p : ℂ) * trialDensity p ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards [positiveTrialVector_coeFn] with p hp
      rw [RCLike.inner_apply', hp, conj_trialDensity]
      by_cases hmem : p ∈ Ioc (0 : ℝ) (1 / 2)
      · simp only [trialDensity, indicator_of_mem hmem]
      · simp only [trialDensity, indicator_of_notMem hmem, mul_zero]
    _ = ∫ p in (0 : ℝ)..(1 / 2 : ℝ), (trialPolynomial p : ℂ) * (trialPolynomial p : ℂ) :=
      integral_mul_trialDensity _
    _ = ((∫ p in (0 : ℝ)..(1 / 2 : ℝ), trialPolynomial p ^ 2 : ℝ) : ℂ) := by
      simp_rw [← ofReal_mul, ← pow_two]
      exact intervalIntegral.integral_ofReal
    _ = _ := by rw [trialPolynomial_norm_sq]; norm_num

theorem positiveTrialVector_norm_sq : ‖positiveTrialVector‖ ^ 2 = 7 / 6 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ H, positiveTrialVector_inner_self]
  norm_num

theorem positiveTrialVector_ne_zero : positiveTrialVector ≠ 0 := by
  intro hzero
  have h := positiveTrialVector_norm_sq
  rw [hzero, norm_zero] at h
  norm_num at h

/-- The positive trial integral is exactly the quadratic form of the
bounded operator on the explicitly constructed `L²` vector. -/
theorem IsKernelOperator.inner_positiveTrialVector {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) :
    inner ℂ positiveTrialVector (B positiveTrialVector) = (trialQuadratic : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ p : ℝ, entireKernelIntegral positiveTrialVector (p : ℂ) * trialDensity p
        ∂halfLineMeasure := by
      apply integral_congr_ae
      filter_upwards [positiveTrialVector_coeFn, hB positiveTrialVector] with p hp hBp
      rw [RCLike.inner_apply', hp, hBp, conj_trialDensity]
      ring
    _ = ∫ p in (0 : ℝ)..(1 / 2 : ℝ),
        entireKernelIntegral positiveTrialVector (p : ℂ) * (trialPolynomial p : ℂ) :=
      integral_mul_trialDensity _
    _ = _ := by
      simp_rw [entireKernelIntegral_positiveTrialVector, ← ofReal_mul]
      rw [intervalIntegral.integral_ofReal]
      congr 1
      unfold trialQuadratic
      apply intervalIntegral.integral_congr
      intro p _
      dsimp only
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      intro q _
      ring

theorem IsKernelOperator.re_inner_positiveTrialVector {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) :
    (inner ℂ positiveTrialVector (B positiveTrialVector)).re = trialQuadratic := by
  rw [hB.inner_positiveTrialVector, ofReal_re]

theorem IsKernelOperator.positiveTrialVector_pos {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) :
    0 < (inner ℂ positiveTrialVector (B positiveTrialVector)).re := by
  rw [hB.re_inner_positiveTrialVector]
  exact trialQuadratic_pos

theorem IsKernelOperator.positive_witness {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) : ∃ f : H, 0 < (inner ℂ f (B f)).re :=
  ⟨positiveTrialVector, hB.positiveTrialVector_pos⟩

end BrackenMelloy
