module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic

/-!
# The Bracken–Melloy kernel

The removable singularities are filled in at the definition.  This file concerns
the actual kernel of equation (1.1), independently of any bounded-operator model.
-/

@[expose] public section

noncomputable section

namespace BrackenMelloy

/-- The entire extension of the unnormalised sinc function. -/
def complexSinc : ℂ → ℂ := dslope Complex.sin 0

@[simp] theorem complexSinc_zero : complexSinc 0 = 1 := by
  simp [complexSinc, Complex.deriv_sin]

theorem complexSinc_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    complexSinc z = Complex.sin z / z := by
  simp [complexSinc, dslope_of_ne _ hz, slope, div_eq_mul_inv, mul_comm]

@[fun_prop] theorem analyticAt_complexSinc (z : ℂ) : AnalyticAt ℂ complexSinc z :=
  Complex.analyticAt_sin.dslope 0

theorem differentiable_complexSinc : Differentiable ℂ complexSinc :=
  fun z => (analyticAt_complexSinc z).differentiableAt

@[fun_prop] theorem continuous_complexSinc : Continuous complexSinc :=
  differentiable_complexSinc.continuous

@[simp] theorem mul_complexSinc (z : ℂ) : z * complexSinc z = Complex.sin z := by
  simpa [complexSinc, smul_eq_mul] using sub_smul_dslope Complex.sin 0 z

@[simp] theorem complexSinc_ofReal (x : ℝ) :
    complexSinc (x : ℂ) = (Real.sinc x : ℂ) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [complexSinc_of_ne_zero (by exact_mod_cast hx), Real.sinc_of_ne_zero hx]
    simp

/-- The real kernel, with the correct diagonal value. -/
def kernel (p q : ℝ) : ℝ := -(p + q) / Real.pi * Real.sinc (p ^ 2 - q ^ 2)

/-- The entire continuation in either variable. -/
def kernelComplex (z w : ℂ) : ℂ :=
  -(z + w) / (Real.pi : ℂ) * complexSinc (z ^ 2 - w ^ 2)

@[simp] theorem kernelComplex_ofReal (p q : ℝ) :
    kernelComplex p q = (kernel p q : ℂ) := by
  simp only [kernelComplex, kernel, ← Complex.ofReal_pow, ← Complex.ofReal_sub,
    complexSinc_ofReal, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_add]

@[simp] theorem kernel_diag (p : ℝ) : kernel p p = -2 * p / Real.pi := by
  simp [kernel]
  ring

@[simp] theorem kernelComplex_diag (z : ℂ) :
    kernelComplex z z = -2 * z / (Real.pi : ℂ) := by
  simp [kernelComplex]
  ring

theorem kernel_symmetric (p q : ℝ) : kernel p q = kernel q p := by
  have h : q ^ 2 - p ^ 2 = -(p ^ 2 - q ^ 2) := by ring
  unfold kernel
  rw [h, Real.sinc_neg, add_comm q p]

theorem continuous_kernel : Continuous (fun x : ℝ × ℝ => kernel x.1 x.2) := by
  unfold kernel
  fun_prop

theorem analyticAt_kernelComplex (w z : ℂ) :
    AnalyticAt ℂ (fun z => kernelComplex z w) z := by
  unfold kernelComplex
  fun_prop

theorem differentiable_kernelComplex (w : ℂ) :
    Differentiable ℂ (fun z => kernelComplex z w) :=
  fun z => (analyticAt_kernelComplex w z).differentiableAt

theorem continuous_kernelComplex :
    Continuous (fun x : ℂ × ℂ => kernelComplex x.1 x.2) := by
  unfold kernelComplex
  fun_prop

theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx]
    field_simp

theorem kernel_eq_div {p q : ℝ} (hpq : p ≠ q) :
    kernel p q = -Real.sin (p ^ 2 - q ^ 2) / (Real.pi * (p - q)) := by
  apply (eq_div_iff (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hpq))).2
  unfold kernel
  have h := mul_sinc (p ^ 2 - q ^ 2)
  field_simp
  nlinarith [h]

theorem kernelComplex_eq_div {z w : ℂ} (hzw : z ≠ w) :
    kernelComplex z w =
      -Complex.sin (z ^ 2 - w ^ 2) / ((Real.pi : ℂ) * (z - w)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply (eq_div_iff (mul_ne_zero hpi (sub_ne_zero.mpr hzw))).2
  unfold kernelComplex
  have h := mul_complexSinc (z ^ 2 - w ^ 2)
  field_simp
  linear_combination -h

theorem abs_kernel_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |kernel p q| ≤ (p + q) / Real.pi := by
  rw [kernel, abs_mul, abs_div, abs_neg,
    abs_of_nonneg (add_nonneg hp hq), abs_of_pos Real.pi_pos]
  exact mul_le_of_le_one_right (div_nonneg (add_nonneg hp hq) Real.pi_pos.le)
    (Real.abs_sinc_le_one _)

end BrackenMelloy
