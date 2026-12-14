module

public import BrackenMelloy.Localization.ContourShift
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Concrete estimates for the regularized tail contour -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology FourierTransform

namespace BrackenMelloy

private theorem cos_twice_nonneg {y : ℝ} (hy : y ∈ Icc (-Real.pi / 4) 0) :
    0 ≤ Real.cos (2 * y) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩

private theorem sin_twice_nonpos {y : ℝ} (hy : y ∈ Icc (-Real.pi / 4) 0) :
    Real.sin (2 * y) ≤ 0 :=
  Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hy.2]) (by linarith [hy.1, Real.pi_pos])

theorem tail_damping_lower_bound {ε y : ℝ} (hε : 0 < ε)
    (hy : y ∈ Icc (-Real.pi / 4) 0) :
    min ε 2 ≤ ε * Real.cos (2 * y) - 2 * Real.sin (2 * y) := by
  have hc := cos_twice_nonneg hy
  have hs := sin_twice_nonpos hy
  have hcs : 1 ≤ Real.cos (2 * y) - Real.sin (2 * y) := by
    have hid := Real.sin_sq_add_cos_sq (2 * y)
    have hp := mul_nonpos_of_nonneg_of_nonpos hc hs
    nlinarith
  have hδ : 0 < min ε 2 := lt_min hε (by norm_num)
  have h₁ := mul_nonneg (sub_nonneg.mpr (min_le_left ε 2)) hc
  have h₂ := mul_nonneg (sub_nonneg.mpr (min_le_right ε 2)) (neg_nonneg.mpr hs)
  have h₃ := mul_le_mul_of_nonneg_left hcs hδ.le
  nlinarith

theorem norm_exp_twice (x y : ℝ) :
    ‖Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I))‖ = Real.exp (2 * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp

private theorem re_exp_twice (x y : ℝ) :
    (Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I))).re =
      Real.exp (2 * x) * Real.cos (2 * y) := by
  rw [Complex.exp_re]
  simp

private theorem im_exp_twice (x y : ℝ) :
    (Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I))).im =
      Real.exp (2 * x) * Real.sin (2 * y) := by
  rw [Complex.exp_im]
  simp

theorem tail_damping_re (ε x y : ℝ) :
    (((ε : ℂ) + 2 * Complex.I) *
      Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I))).re =
      Real.exp (2 * x) * (ε * Real.cos (2 * y) - 2 * Real.sin (2 * y)) := by
  rw [Complex.mul_re, re_exp_twice, im_exp_twice]
  simp
  ring

theorem norm_tail_damping_le {ε y : ℝ} (hε : 0 < ε)
    (hy : y ∈ Icc (-Real.pi / 4) 0) (x : ℝ) :
    ‖Complex.exp (-((ε : ℂ) + 2 * Complex.I) *
      Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
      Real.exp (-(min ε 2 * Real.exp (2 * x))) := by
  rw [neg_mul, Complex.norm_exp, Complex.neg_re, tail_damping_re]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right (tail_damping_lower_bound hε hy)
    (Real.exp_pos (2 * x)).le]

theorem norm_tail_cutoff_le_two {α y : ℝ} (hα : 0 ≤ α)
    (hy : y ∈ Icc (-Real.pi / 4) 0) (x : ℝ) :
    ‖1 - Complex.exp (-(α : ℂ) *
      Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤ 2 := by
  have hsmall : ‖Complex.exp (-(α : ℂ) *
      Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, re_exp_twice]
    exact neg_nonpos.mpr (mul_nonneg hα (mul_nonneg (Real.exp_pos _).le (cos_twice_nonneg hy)))
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(α : ℂ) *
        Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith

theorem norm_analyticTailSymbol_le_right {α ε y : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hy : y ∈ Icc (-Real.pi / 4) 0) (x : ℝ) :
    ‖analyticTailSymbol α ε ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * Real.exp (-(min ε 2 * Real.exp (2 * x))) := by
  rw [analyticTailSymbol, norm_mul]
  exact mul_le_mul (norm_tail_cutoff_le_two hα hy x) (norm_tail_damping_le hε hy x)
    (norm_nonneg _) (by norm_num)

theorem norm_tail_cutoff_le_left {α x y : ℝ} (hα : 0 ≤ α) (hx : x ≤ 0) :
    ‖1 - Complex.exp (-(α : ℂ) *
      Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
      (α * Real.exp α) * Real.exp (2 * x) := by
  have hn : ‖-(α : ℂ) * Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I))‖ =
      α * Real.exp (2 * x) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα,
      norm_exp_twice]
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp
    (-(α : ℂ) * Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I))) 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, hn, norm_sub_rev] at h
  have hu : Real.exp (2 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : Real.exp (α * Real.exp (2 * x)) ≤ Real.exp α :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hα hu)
  calc
    _ ≤ (α * Real.exp (2 * x)) * Real.exp (α * Real.exp (2 * x)) := h
    _ ≤ (α * Real.exp (2 * x)) * Real.exp α :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hα (Real.exp_pos _).le)
    _ = _ := by ring

theorem norm_analyticTailSymbol_le_left {α ε x y : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hy : y ∈ Icc (-Real.pi / 4) 0) (hx : x ≤ 0) :
    ‖analyticTailSymbol α ε ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (α * Real.exp α) * Real.exp (2 * x) := by
  have hdam : ‖Complex.exp (-((ε : ℂ) + 2 * Complex.I) *
      Complex.exp (2 * ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤ 1 :=
    (norm_tail_damping_le hε hy x).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (le_min hε.le (by norm_num)) (Real.exp_pos _).le)))
  rw [analyticTailSymbol, norm_mul]
  simpa using mul_le_mul (norm_tail_cutoff_le_left hα hx) hdam (norm_nonneg _) (by positivity)

theorem norm_analyticTailSymbol_le_exp_right {α ε y : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hy : y ∈ Icc (-Real.pi / 4) 0) (x : ℝ) :
    ‖analyticTailSymbol α ε ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      2 * Real.exp ((-(2 * min ε 2)) * x) := by
  refine (norm_analyticTailSymbol_le_right hα hε hy x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have hδ : 0 ≤ min ε 2 := le_min hε.le (by norm_num)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * x)) hδ
  nlinarith

theorem integrable_analyticTailSymbol_horizontal {α ε y : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hy : y ∈ Icc (-Real.pi / 4) 0) :
    Integrable (fun x : ℝ ↦ analyticTailSymbol α ε ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hc : Continuous (fun x : ℝ ↦ analyticTailSymbol α ε ((x : ℂ) + (y : ℂ) * Complex.I)) :=
    (differentiable_analyticTailSymbol α ε).continuous.comp (by fun_prop)
  have hl : IntegrableOn
      (fun x : ℝ ↦ analyticTailSymbol α ε ((x : ℂ) + (y : ℂ) * Complex.I)) (Iic 0) := by
    refine ((integrableOn_exp_mul_Iic (a := 2) (by norm_num) 0).const_mul
      (α * Real.exp α)).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    exact norm_analyticTailSymbol_le_left hα hε hy hx
  have hr : IntegrableOn
      (fun x : ℝ ↦ analyticTailSymbol α ε ((x : ℂ) + (y : ℂ) * Complex.I)) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (a := -(2 * min ε 2))
      (by have := lt_min hε (show (0 : ℝ) < 2 by norm_num); linarith) 0).const_mul 2).mono'
      hc.aestronglyMeasurable (.of_forall fun x ↦ norm_analyticTailSymbol_le_exp_right hα hε hy x)
  simpa only [Iic_union_Ioi, integrableOn_univ] using hl.union hr

/-- The entire integrand of the Fourier transform, in mathlib normalization. -/
def tailFourierIntegrand (α ε s : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) * z) * analyticTailSymbol α ε z

theorem differentiable_tailFourierIntegrand (α ε s : ℝ) :
    Differentiable ℂ (tailFourierIntegrand α ε s) := by
  unfold tailFourierIntegrand
  apply Differentiable.mul
  · fun_prop
  · exact differentiable_analyticTailSymbol α ε

private theorem norm_fourier_exponential (s x y : ℝ) :
    ‖Complex.exp (-(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) *
      ((x : ℂ) + (y : ℂ) * Complex.I))‖ = Real.exp (2 * Real.pi * s * y) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem norm_tailFourierIntegrand_le {α ε y : ℝ} (hy : y ∈ Icc (-Real.pi / 4) 0)
    (s x : ℝ) :
    ‖tailFourierIntegrand α ε s ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.exp (Real.pi ^ 2 / 2 * |s|) *
        ‖analyticTailSymbol α ε ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  have hsy : s * y ≤ |s| * (Real.pi / 4) := by
    calc
      s * y ≤ |s * y| := le_abs_self _
      _ = |s| * |y| := abs_mul _ _
      _ ≤ |s| * (Real.pi / 4) := mul_le_mul_of_nonneg_left
        (by rw [abs_of_nonpos hy.2]; linarith [hy.1]) (abs_nonneg _)
  have hfreq : 2 * Real.pi * s * y ≤ Real.pi ^ 2 / 2 * |s| := by
    have h := mul_le_mul_of_nonneg_left hsy (by positivity : 0 ≤ 2 * Real.pi)
    nlinarith
  rw [tailFourierIntegrand, norm_mul, norm_fourier_exponential]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hfreq) (norm_nonneg _)

theorem integrable_tailFourierIntegrand_horizontal {α ε y : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hy : y ∈ Icc (-Real.pi / 4) 0) (s : ℝ) :
    Integrable (fun x : ℝ ↦ tailFourierIntegrand α ε s ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  apply (integrable_analyticTailSymbol_horizontal hα hε hy).bdd_mul
    (show AEStronglyMeasurable (fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) *
        ((x : ℂ) + (y : ℂ) * Complex.I))) from (by fun_prop : Continuous _).aestronglyMeasurable)
  exact .of_forall fun x ↦ (norm_fourier_exponential s x y).le

private theorem tail_uIoc_mem {y : ℝ} (hy : y ∈ uIoc (0 : ℝ) (-Real.pi / 4)) :
    y ∈ Icc (-Real.pi / 4) 0 := by
  have := uIoc_subset_uIcc hy
  simpa only [uIcc_of_ge (by linarith [Real.pi_pos] : -Real.pi / 4 ≤ (0 : ℝ))] using this

theorem tendsto_tailFourierIntegrand_vertical_left {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (s : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ y : ℝ in 0..(-Real.pi / 4),
      tailFourierIntegrand α ε s (-(R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  let C := Real.exp (Real.pi ^ 2 / 2 * |s|) * (α * Real.exp α)
  have hbound : ∀ᶠ R : ℝ in atTop,
      ‖∫ y : ℝ in 0..(-Real.pi / 4), tailFourierIntegrand α ε s
        (-(R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          C * Real.exp (-(2 * R)) * |(-Real.pi / 4) - 0| := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have hy' := tail_uIoc_mem hy
    have h := (norm_tailFourierIntegrand_le hy' s (-R)).trans
      (mul_le_mul_of_nonneg_left
        (norm_analyticTailSymbol_le_left hα hε hy' (neg_nonpos.mpr hR)) (Real.exp_pos _).le)
    simpa [C, mul_assoc] using h
  apply squeeze_zero_norm' hbound
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (show (0 : ℝ) < 2 by norm_num) tendsto_id)
  simpa using (h.const_mul C).mul_const |(-Real.pi / 4) - 0|

theorem tendsto_tailFourierIntegrand_vertical_right {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (s : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ y : ℝ in 0..(-Real.pi / 4),
      tailFourierIntegrand α ε s ((R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
  let C := Real.exp (Real.pi ^ 2 / 2 * |s|) * 2
  have hbound (R : ℝ) :
      ‖∫ y : ℝ in 0..(-Real.pi / 4), tailFourierIntegrand α ε s
        ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          C * Real.exp (-(2 * min ε 2 * R)) * |(-Real.pi / 4) - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have hy' := tail_uIoc_mem hy
    have h := (norm_tailFourierIntegrand_le hy' s R).trans
      (mul_le_mul_of_nonneg_left
        (norm_analyticTailSymbol_le_exp_right hα hε hy' R) (Real.exp_pos _).le)
    simpa [C, mul_assoc] using h
  apply squeeze_zero_norm hbound
  have hδ : 0 < 2 * min ε 2 := mul_pos (by norm_num) (lt_min hε (by norm_num))
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hδ tendsto_id)
  simpa using (h.const_mul C).mul_const |(-Real.pi / 4) - 0|

/-- The actual, fully justified contour shift for the regularized tail symbol. -/
theorem tailFourierIntegrand_contour_shift {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (s : ℝ) :
    (∫ x : ℝ, tailFourierIntegrand α ε s (x : ℂ)) =
      ∫ x : ℝ, tailFourierIntegrand α ε s
        ((x : ℂ) + ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
    integral_horizontal_shift_eq (a := 0) (b := -Real.pi / 4)
      (differentiable_tailFourierIntegrand α ε s)
      (integrable_tailFourierIntegrand_horizontal hα hε ⟨by linarith [Real.pi_pos], le_rfl⟩ s)
      (integrable_tailFourierIntegrand_horizontal hα hε ⟨le_rfl, by linarith [Real.pi_pos]⟩ s)
      (tendsto_tailFourierIntegrand_vertical_left hα hε s)
      (tendsto_tailFourierIntegrand_vertical_right hα hε s)

/-- The regularized multiplier on the real axis. -/
def regularizedTailSymbol (α ε x : ℝ) : ℂ := analyticTailSymbol α ε (x : ℂ)

theorem integrable_regularizedTailSymbol {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) :
    Integrable (regularizedTailSymbol α ε) := by
  change Integrable (fun x : ℝ ↦ analyticTailSymbol α ε (x : ℂ))
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
    integrable_analyticTailSymbol_horizontal hα hε
      (show (0 : ℝ) ∈ Icc (-Real.pi / 4) 0 from ⟨by linarith [Real.pi_pos], le_rfl⟩)

theorem integrable_shiftedTailSymbol {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) :
    Integrable (shiftedTailSymbol α ε) := by
  have h := integrable_analyticTailSymbol_horizontal hα hε
    (show -Real.pi / 4 ∈ Icc (-Real.pi / 4) 0 from ⟨le_rfl, by linarith [Real.pi_pos]⟩)
  have heq : (fun x : ℝ ↦ analyticTailSymbol α ε
      ((x : ℂ) + ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I)) = shiftedTailSymbol α ε := by
    funext x
    rw [show (x : ℂ) + ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I =
      (x : ℂ) - (Real.pi : ℂ) / 4 * Complex.I by push_cast; ring]
    exact analyticTailSymbol_shift α ε x
  rwa [heq] at h

theorem fourier_eq_integral_exponential (v : ℝ → ℂ) (s : ℝ) :
    𝓕 v s = ∫ x : ℝ, Complex.exp (-(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) *
      (x : ℂ)) * v x := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [Real.inner_apply, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem tailFourierIntegrand_shift (α ε s x : ℝ) :
    tailFourierIntegrand α ε s ((x : ℂ) + ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      (Real.exp (-(Real.pi ^ 2 * s / 2)) : ℂ) *
        (Complex.exp (-(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) * (x : ℂ)) *
          shiftedTailSymbol α ε x) := by
  have hz : (x : ℂ) + ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I =
      (x : ℂ) - (Real.pi : ℂ) / 4 * Complex.I := by push_cast; ring
  rw [tailFourierIntegrand, hz, analyticTailSymbol_shift]
  have hexp : -(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) *
      ((x : ℂ) - (Real.pi : ℂ) / 4 * Complex.I) =
        (-(Real.pi ^ 2 * s / 2) : ℝ) +
          (-(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) * (x : ℂ)) := by
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
  exact mul_assoc _ _ _

/-- The Fourier-contour identity used in the tail bound, with all convergence
and vertical-side estimates proved for the actual regularized symbol. -/
theorem fourier_regularizedTailSymbol {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (s : ℝ) :
    𝓕 (regularizedTailSymbol α ε) s =
      (Real.exp (-(Real.pi ^ 2 * s / 2)) : ℂ) * 𝓕 (shiftedTailSymbol α ε) s := by
  calc
    𝓕 (regularizedTailSymbol α ε) s =
        ∫ x : ℝ, tailFourierIntegrand α ε s (x : ℂ) :=
      fourier_eq_integral_exponential _ _
    _ = ∫ x : ℝ, tailFourierIntegrand α ε s
        ((x : ℂ) + ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I) :=
      tailFourierIntegrand_contour_shift hα hε s
    _ = (Real.exp (-(Real.pi ^ 2 * s / 2)) : ℂ) *
        ∫ x : ℝ, Complex.exp (-(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) * (x : ℂ)) *
          shiftedTailSymbol α ε x := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ tailFourierIntegrand_shift α ε s x)
    _ = (Real.exp (-(Real.pi ^ 2 * s / 2)) : ℂ) * 𝓕 (shiftedTailSymbol α ε) s := by
      rw [fourier_eq_integral_exponential]

end BrackenMelloy
