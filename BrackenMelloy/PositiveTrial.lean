module

public import BrackenMelloy.Kernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# An explicit positive quadratic form

The polynomial trial function is `3 - 10p` on `(0, 1/2)`.  All estimates
are exact; numerical quadrature is not used.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace BrackenMelloy

theorem abs_sinc_sub_one_le (x : ℝ) :
    |Real.sinc x - 1| ≤ x ^ 2 / 6 := by
  by_cases hx : x = 0
  · simp [hx]
  have habs : 0 < |x| := abs_pos.mpr hx
  rw [Real.sinc_of_ne_zero hx, div_sub_one hx, abs_div]
  calc
    |Real.sin x - x| / |x| ≤ (|x| ^ 3 / 6) / |x| := by
      gcongr
      simpa [abs_sub_comm] using Real.abs_sub_sin_le x
    _ = x ^ 2 / 6 := by
      rw [pow_succ]
      field_simp
      nlinarith [sq_abs x]

def trialPolynomial (p : ℝ) : ℝ := 3 - 10 * p

theorem abs_trialPolynomial_le {p : ℝ} (hp : p ∈ Icc 0 (1 / 2 : ℝ)) :
    |trialPolynomial p| ≤ 3 := by
  rw [abs_le]
  constructor <;> dsimp [trialPolynomial] <;> linarith [hp.1, hp.2]

theorem abs_sinc_sq_sub_sq_sub_one_le {p q : ℝ}
    (hp : p ∈ Icc 0 (1 / 2 : ℝ)) (hq : q ∈ Icc 0 (1 / 2 : ℝ)) :
    |Real.sinc (p ^ 2 - q ^ 2) - 1| ≤ 1 / 96 := by
  have hp2 : p ^ 2 ≤ 1 / 4 := by nlinarith [hp.1, hp.2]
  have hq2 : q ^ 2 ≤ 1 / 4 := by nlinarith [hq.1, hq.2]
  have hdiff : |p ^ 2 - q ^ 2| ≤ 1 / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p, sq_nonneg q]
  have hsq : (p ^ 2 - q ^ 2) ^ 2 ≤ 1 / 16 := by
    nlinarith [sq_abs (p ^ 2 - q ^ 2), abs_nonneg (p ^ 2 - q ^ 2)]
  exact (abs_sinc_sub_one_le _).trans (by linarith)

def scaledTrialIntegrand (p q : ℝ) : ℝ :=
  -trialPolynomial p * (p + q) * Real.sinc (p ^ 2 - q ^ 2) * trialPolynomial q

def trialLowerIntegrand (p q : ℝ) : ℝ :=
  -trialPolynomial p * (p + q) * trialPolynomial q - 3 / 32 * (p + q)

theorem trial_integrand_lower {p q : ℝ}
    (hp : p ∈ Icc 0 (1 / 2 : ℝ)) (hq : q ∈ Icc 0 (1 / 2 : ℝ)) :
    trialLowerIntegrand p q ≤ scaledTrialIntegrand p q := by
  have hpq : 0 ≤ p + q := add_nonneg hp.1 hq.1
  have herror :
      |scaledTrialIntegrand p q - (-trialPolynomial p * (p + q) * trialPolynomial q)|
        ≤ 3 / 32 * (p + q) := by
    have heq : scaledTrialIntegrand p q -
        (-trialPolynomial p * (p + q) * trialPolynomial q) =
        -trialPolynomial p * trialPolynomial q * (p + q) *
          (Real.sinc (p ^ 2 - q ^ 2) - 1) := by
      unfold scaledTrialIntegrand
      ring
    rw [heq, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hpq]
    calc
      |trialPolynomial p| * |trialPolynomial q| * (p + q) *
          |Real.sinc (p ^ 2 - q ^ 2) - 1| ≤ 3 * 3 * (p + q) * (1 / 96) := by
        gcongr
        · exact abs_trialPolynomial_le hp
        · exact abs_trialPolynomial_le hq
        · exact abs_sinc_sq_sub_sq_sub_one_le hp hq
      _ = 3 / 32 * (p + q) := by ring
  have h := (abs_le.mp herror).1
  unfold trialLowerIntegrand
  linarith

theorem scaledTrialIntegrand_eq (p q : ℝ) :
    scaledTrialIntegrand p q =
      Real.pi * (trialPolynomial p * kernel p q * trialPolynomial q) := by
  unfold scaledTrialIntegrand kernel
  field_simp

@[fun_prop] theorem continuous_scaledTrialIntegrand :
    Continuous (Function.uncurry scaledTrialIntegrand) := by
  unfold scaledTrialIntegrand trialPolynomial Function.uncurry
  fun_prop

@[fun_prop] theorem continuous_trialLowerIntegrand :
    Continuous (Function.uncurry trialLowerIntegrand) := by
  unfold trialLowerIntegrand trialPolynomial Function.uncurry
  fun_prop

private theorem integral_linear_half (c : ℝ) :
    (∫ x in (0 : ℝ)..(1 / 2 : ℝ), c * x) = c / 8 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
  ring

theorem integral_trialLowerIntegrand (p : ℝ) :
    (∫ q in (0 : ℝ)..(1 / 2 : ℝ), trialLowerIntegrand p q) =
      (5 / 2 : ℝ) * p ^ 2 - (233 / 192 : ℝ) * p + 29 / 256 := by
  have h : (fun q => trialLowerIntegrand p q) =
      (fun q => (60 * p - 100 * p ^ 2 - 291 / 32) * q +
        (30 - 100 * p) * q ^ 2 + (30 * p ^ 2 - (291 / 32) * p)) := by
    funext q
    unfold trialLowerIntegrand trialPolynomial
    ring
  rw [h]
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [intervalIntegral.integral_add, integral_linear_half, intervalIntegral.integral_const_mul,
    integral_pow,
    intervalIntegral.integral_const]
  ring

theorem integral_integral_trialLowerIntegrand :
    (∫ p in (0 : ℝ)..(1 / 2 : ℝ),
      ∫ q in (0 : ℝ)..(1 / 2 : ℝ), trialLowerIntegrand p q) = 7 / 768 := by
  simp_rw [integral_trialLowerIntegrand]
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub, integral_linear_half,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const]
  norm_num

private theorem continuous_intervalIntegral_parameter
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (a b : ℝ) (hab : a ≤ b) :
    Continuous (fun p => ∫ q in a..b, F p q) := by
  have heq : (fun p => ∫ q in a..b, F p q) =
      (fun p => ∫ q in Icc a b, F p q) := by
    funext p
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  rw [heq]
  exact continuous_parametric_integral_of_continuous hF isCompact_Icc

theorem scaled_trial_integral_lower :
    (7 / 768 : ℝ) ≤ ∫ p in (0 : ℝ)..(1 / 2 : ℝ),
      ∫ q in (0 : ℝ)..(1 / 2 : ℝ), scaledTrialIntegrand p q := by
  rw [← integral_integral_trialLowerIntegrand]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_intervalIntegral_parameter continuous_trialLowerIntegrand
      0 (1 / 2) (by norm_num)).intervalIntegrable _ _)
    ((continuous_intervalIntegral_parameter continuous_scaledTrialIntegrand
      0 (1 / 2) (by norm_num)).intervalIntegrable _ _)
  intro p hp
  have hc₁ : Continuous (trialLowerIntegrand p) :=
    continuous_trialLowerIntegrand.comp (continuous_const.prodMk continuous_id)
  have hc₂ : Continuous (scaledTrialIntegrand p) :=
    continuous_scaledTrialIntegrand.comp (continuous_const.prodMk continuous_id)
  apply intervalIntegral.integral_mono_on (by norm_num)
    (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _)
  intro q hq
  exact trial_integrand_lower hp hq

/-- The compactly supported polynomial's quadratic form, written as an ordinary
double integral of the exact Bracken–Melloy kernel. -/
def trialQuadratic : ℝ :=
  ∫ p in (0 : ℝ)..(1 / 2 : ℝ), ∫ q in (0 : ℝ)..(1 / 2 : ℝ),
    trialPolynomial p * kernel p q * trialPolynomial q

theorem pi_mul_trialQuadratic_lower : (7 / 768 : ℝ) ≤ Real.pi * trialQuadratic := by
  have h := scaled_trial_integral_lower
  simpa only [scaledTrialIntegrand_eq, intervalIntegral.integral_const_mul,
    trialQuadratic] using h

theorem trialQuadratic_pos : 0 < trialQuadratic := by
  have h : 0 < Real.pi * trialQuadratic :=
    lt_of_lt_of_le (by norm_num) pi_mul_trialQuadratic_lower
  exact (mul_pos_iff_of_pos_left Real.pi_pos).mp h

theorem trialPolynomial_norm_sq :
    (∫ p in (0 : ℝ)..(1 / 2 : ℝ), trialPolynomial p ^ 2) = 7 / 6 := by
  have h : (fun p => trialPolynomial p ^ 2) =
      (fun p : ℝ => 100 * p ^ 2 - 60 * p + 9) := by
    funext p
    unfold trialPolynomial
    ring
  rw [h]
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [intervalIntegral.integral_add, intervalIntegral.integral_sub, integral_linear_half,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const]
  norm_num

end BrackenMelloy
