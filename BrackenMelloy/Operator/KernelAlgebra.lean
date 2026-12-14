module

public import BrackenMelloy.Operator.LogisticFourier
public import BrackenMelloy.Kernel

/-! # Exact algebra relating the logarithmic and half-line kernels -/

@[expose] public section

noncomputable section

open Complex

namespace BrackenMelloy

lemma phase_cross_sub (x t : ℝ) :
    phase x * star (phase t) - star (phase x) * phase t =
      2 * I * (Real.sin ((Real.exp x) ^ 2 - (Real.exp t) ^ 2) : ℂ) := by
  have he (r : ℝ) : Real.exp (2 * r) = (Real.exp r) ^ 2 := by
    rw [two_mul, Real.exp_add, pow_two]
  have h₁ : phase x * star (phase t) =
      exp (((Real.exp x) ^ 2 - (Real.exp t) ^ 2 : ℝ) * I) := by
    unfold phase
    rw [Complex.star_def, ← exp_conj, ← exp_add]
    congr 1
    simp only [he, ofReal_sub, ofReal_pow, map_mul, map_pow, conj_ofReal, conj_I]
    ring
  have h₂ : star (phase x) * phase t =
      exp (-((Real.exp x) ^ 2 - (Real.exp t) ^ 2 : ℝ) * I) := by
    unfold phase
    rw [Complex.star_def, ← exp_conj, ← exp_add]
    congr 1
    simp only [he, ofReal_sub, ofReal_pow, map_mul, map_pow, conj_ofReal, conj_I]
    ring
  rw [h₁, h₂, ← cos_add_sin_I, ← cos_sub_sin_I, ← ofReal_sin]
  ring

lemma exp_half_mul_two_sinh (x y : ℝ) :
    Real.exp (x / 2) * Real.exp ((y + x) / 2) * (2 * Real.sinh (y / 2)) =
      Real.exp (y + x) - Real.exp x := by
  rw [Real.sinh_eq]
  have h₁ : Real.exp (x / 2) * Real.exp ((y + x) / 2) * Real.exp (y / 2) =
      Real.exp (y + x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h₂ : Real.exp (x / 2) * Real.exp ((y + x) / 2) * Real.exp (-(y / 2)) =
      Real.exp x := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  linear_combination h₁ - h₂

/-- The phase difference cancels the apparent hyperbolic singularity and
gives precisely the kernel in the original positive coordinates. -/
theorem logisticKernel_phase_eq_kernel (x y : ℝ) (hy : y ≠ 0) :
    logisticKernel y *
      (phase x * star (phase (y + x)) - star (phase x) * phase (y + x)) =
    (Real.exp (x / 2) : ℂ) * (Real.exp ((y + x) / 2) : ℂ) *
      (kernel (Real.exp x) (Real.exp (y + x)) : ℂ) := by
  have hne : Real.exp x ≠ Real.exp (y + x) := by
    intro heq
    have := Real.exp_injective heq
    exact hy (by linarith)
  have hj := exp_half_mul_two_sinh x y
  have hs : Real.sinh (y / 2) ≠ 0 := by
    intro hs
    rw [hs] at hj
    simp only [mul_zero] at hj
    exact hne (sub_eq_zero.mp hj.symm).symm
  have hsC : (Real.sinh (y / 2) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdC : ((Real.exp x : ℂ) - (Real.exp (y + x) : ℂ)) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne
  have hjC : (Real.exp (x / 2) : ℂ) * (Real.exp ((y + x) / 2) : ℂ) *
      (2 * (Real.sinh (y / 2) : ℂ)) =
      (Real.exp (y + x) : ℂ) - (Real.exp x : ℂ) := by exact_mod_cast hj
  rw [phase_cross_sub, kernel_eq_div hne]
  unfold logisticKernel
  simp only [ofReal_div, ofReal_neg, ofReal_mul, ofReal_sub]
  field_simp
  ring_nf
  simp only [I_sq]
  ring_nf at hjC
  simp only [add_comm y x, add_comm (y * (1 / 2)) (x * (1 / 2))]
  linear_combination 2 * (Real.sin (Real.exp x ^ 2 - Real.exp (x + y) ^ 2) : ℂ) * hjC

end BrackenMelloy
