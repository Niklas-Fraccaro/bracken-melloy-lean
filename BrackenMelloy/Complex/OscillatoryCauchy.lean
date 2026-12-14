module

public import BrackenMelloy.Complex.RegularizedCauchy
public import BrackenMelloy.Complex.Wronskian

/-!
# Oscillatory Cauchy transforms for the Bracken–Melloy kernel

The two signs in the paper are instances of one real phase parameter.  The
regularized transforms give global entire parts of the logarithmic formulas.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology MeasureTheory

namespace BrackenMelloy

namespace ComplexAnalysis

def quadraticPhase (s : ℝ) (z : ℂ) : ℂ := exp ((s : ℂ) * I * z ^ 2)

def oscillatoryDensity (s : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  quadraticPhase s z * f z

def gaugedCauchy (s : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  quadraticPhase (-s) z * cauchyTransform (oscillatoryDensity s f) z

def gaugedRegularizedCauchy (s : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  quadraticPhase (-s) z * regularizedCauchy (oscillatoryDensity s f) z

@[fun_prop] theorem differentiable_quadraticPhase (s : ℝ) :
    Differentiable ℂ (quadraticPhase s) := by
  unfold quadraticPhase
  fun_prop

@[simp] theorem quadraticPhase_neg_mul (s : ℝ) (z : ℂ) :
    quadraticPhase (-s) z * quadraticPhase s z = 1 := by
  unfold quadraticPhase
  rw [← exp_add]
  simp

@[simp] theorem quadraticPhase_mul_neg (s : ℝ) (z : ℂ) :
    quadraticPhase s z * quadraticPhase (-s) z = 1 := by
  rw [mul_comm]
  exact quadraticPhase_neg_mul s z

@[simp] theorem norm_quadraticPhase_ofReal (s q : ℝ) :
    ‖quadraticPhase s (q : ℂ)‖ = 1 := by
  simp [quadraticPhase, norm_exp, mul_re, mul_im, pow_two]

@[simp] theorem norm_oscillatoryDensity_ofReal (s : ℝ) (f : ℂ → ℂ) (q : ℝ) :
    ‖oscillatoryDensity s f (q : ℂ)‖ = ‖f (q : ℂ)‖ := by
  simp [oscillatoryDensity]

theorem memLp_oscillatoryDensity {f : ℂ → ℂ}
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure) (s : ℝ) :
    MemLp (fun q : ℝ => oscillatoryDensity s f (q : ℂ)) 2 halfLineMeasure := by
  have hm : AEStronglyMeasurable (fun q : ℝ => quadraticPhase s (q : ℂ))
      halfLineMeasure :=
    ((differentiable_quadraticPhase s).continuous.comp continuous_ofReal).aestronglyMeasurable
  apply hLp.mono (hm.mul hLp.aestronglyMeasurable)
  exact ae_of_all _ (fun q => (norm_oscillatoryDensity_ofReal s f q).le)

@[fun_prop] theorem differentiable_oscillatoryDensity {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (s : ℝ) :
    Differentiable ℂ (oscillatoryDensity s f) :=
  (differentiable_quadraticPhase s).mul hf

theorem differentiable_gaugedRegularizedCauchy {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure) (s : ℝ) :
    Differentiable ℂ (gaugedRegularizedCauchy s f) :=
  (differentiable_quadraticPhase (-s)).mul
    (differentiable_regularizedCauchy (differentiable_oscillatoryDensity hf s)
      (memLp_oscillatoryDensity hLp s))

/-- A global entire part for the principal logarithmic representation of
each gauged Cauchy transform. -/
theorem gaugedCauchy_eq_logarithmicPart {f : ℂ → ℂ} {z : ℂ}
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure)
    (s : ℝ) (hz : -z ∈ slitPlane) :
    gaugedCauchy s f z =
      logarithmicPart (2 * Real.pi * I)⁻¹ f (gaugedRegularizedCauchy s f) z := by
  have heq := regularizedCauchy_eq_cauchyTransform_add_log
    (memLp_oscillatoryDensity hLp s) hz
  have hC : cauchyTransform (oscillatoryDensity s f) z =
      regularizedCauchy (oscillatoryDensity s f) z -
        (2 * Real.pi * I)⁻¹ * oscillatoryDensity s f z * log (-z) := by
    linear_combination -heq
  rw [gaugedCauchy, hC]
  unfold logarithmicPart gaugedRegularizedCauchy oscillatoryDensity
  calc
    _ = quadraticPhase (-s) z * regularizedCauchy (fun w => quadraticPhase s w * f w) z -
        (2 * Real.pi * I)⁻¹ *
          (quadraticPhase (-s) z * quadraticPhase s z) * f z * log (-z) := by ring
    _ = _ := by rw [quadraticPhase_neg_mul]; ring

theorem gaugedCauchy_eventuallyEq_logarithmicPart {f : ℂ → ℂ} {z : ℂ}
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure)
    (s : ℝ) (hz : -z ∈ slitPlane) :
    gaugedCauchy s f =ᶠ[𝓝 z]
      logarithmicPart (2 * Real.pi * I)⁻¹ f (gaugedRegularizedCauchy s f) := by
  have hΩ : ∀ᶠ w : ℂ in 𝓝 z, -w ∈ slitPlane :=
    (isOpen_slitPlane.preimage continuous_neg).mem_nhds hz
  filter_upwards [hΩ] with w hw
  exact gaugedCauchy_eq_logarithmicPart hLp s hw

theorem differentiableAt_gaugedCauchy {f : ℂ → ℂ} {z : ℂ}
    (hf : Differentiable ℂ f)
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure)
    (s : ℝ) (hz : -z ∈ slitPlane) :
    DifferentiableAt ℂ (gaugedCauchy s f) z :=
  (hasDerivAt_logarithmicPart (hf z)
    (differentiable_gaugedRegularizedCauchy hf hLp s z) hz).differentiableAt
      |>.congr_of_eventuallyEq (gaugedCauchy_eventuallyEq_logarithmicPart hLp s hz)

lemma quadraticPhase_cross_sub (z w : ℂ) :
    quadraticPhase 1 z * quadraticPhase (-1) w -
      quadraticPhase (-1) z * quadraticPhase 1 w =
        2 * I * sin (z ^ 2 - w ^ 2) := by
  have h₁ : quadraticPhase 1 z * quadraticPhase (-1) w =
      exp ((z ^ 2 - w ^ 2) * I) := by
    unfold quadraticPhase
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have h₂ : quadraticPhase (-1) z * quadraticPhase 1 w =
      exp (-(z ^ 2 - w ^ 2) * I) := by
    unfold quadraticPhase
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [h₁, h₂, ← cos_add_sin_I, ← cos_sub_sin_I]
  ring

lemma gaugedCauchy_integrand_sub {z w : ℂ} (hzw : z ≠ w) (v : ℂ) :
    (quadraticPhase 1 z * (2 * Real.pi * I)⁻¹) *
        (quadraticPhase (-1) w * v / (w - z)) -
      (quadraticPhase (-1) z * (2 * Real.pi * I)⁻¹) *
        (quadraticPhase 1 w * v / (w - z)) = kernelComplex z w * v := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hwz : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzw)
  have hzw' : z - w ≠ 0 := sub_ne_zero.mpr hzw
  rw [kernelComplex_eq_div hzw]
  calc
    _ = (2 * Real.pi * I)⁻¹ *
        (quadraticPhase 1 z * quadraticPhase (-1) w -
          quadraticPhase (-1) z * quadraticPhase 1 w) * v / (w - z) := by ring
    _ = _ := by
      rw [quadraticPhase_cross_sub]
      field_simp
      ring

/-- Subtracting the two oscillatory Cauchy transforms gives exactly the
Bracken–Melloy kernel integral. -/
theorem gaugedCauchy_neg_one_sub_one {f : ℂ → ℂ} {z : ℂ}
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure)
    (hz : -z ∈ slitPlane) :
    gaugedCauchy (-1) f z - gaugedCauchy 1 f z =
      ∫ q : ℝ, kernelComplex z q * f (q : ℂ) ∂halfLineMeasure := by
  have h₁ := (integrable_cauchyTransform_integrand hz
    (memLp_oscillatoryDensity hLp (-1))).const_mul
      (quadraticPhase 1 z * (2 * Real.pi * I)⁻¹)
  have h₂ := (integrable_cauchyTransform_integrand hz
    (memLp_oscillatoryDensity hLp 1)).const_mul
      (quadraticPhase (-1) z * (2 * Real.pi * I)⁻¹)
  unfold gaugedCauchy cauchyTransform
  simp only [neg_neg]
  rw [← mul_assoc, ← mul_assoc, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub h₁ h₂]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ q ∂halfLineMeasure, q ∈ Ioi (0 : ℝ) from
    ae_restrict_mem measurableSet_Ioi] with q hq
  have hzq : z ≠ (q : ℂ) := by
    intro heq
    have hne := slitPlane_ne_zero (real_sub_mem_slitPlane hz hq.le)
    exact hne (by rw [heq, sub_self])
  exact gaugedCauchy_integrand_sub hzq (f (q : ℂ))

lemma scalarWronskian_congr {F₁ F₂ G₁ G₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : F₁ =ᶠ[𝓝 z] G₁) (h₂ : F₂ =ᶠ[𝓝 z] G₂) :
    scalarWronskian F₁ F₂ z = scalarWronskian G₁ G₂ z := by
  unfold scalarWronskian
  rw [h₁.eq_of_nhds, h₂.eq_of_nhds, h₁.deriv_eq, h₂.deriv_eq]

/-- Under the actual kernel eigenfunction equation, the explicit entire
Wronskian equals the Wronskian of the paper's two Cauchy transforms. -/
theorem regularizedWronskian_eq_gaugedWronskian {f : ℂ → ℂ} {c z : ℂ}
    (hf : Differentiable ℂ f)
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure)
    (hEig : ∀ w : ℂ,
      (∫ q : ℝ, kernelComplex w q * f (q : ℂ) ∂halfLineMeasure) = c * f w)
    (hf0 : f 0 = 0) (hz : -z ∈ slitPlane) :
    regularizedWronskian (2 * Real.pi * I)⁻¹ c f
        (gaugedRegularizedCauchy (-1) f) z =
      scalarWronskian (gaugedCauchy (-1) f) (gaugedCauchy 1 f) z := by
  rw [regularizedWronskian_eq_scalarWronskian (hf z)
    (differentiable_gaugedRegularizedCauchy hf hLp (-1) z) hf0 hz]
  apply scalarWronskian_congr
  · exact (gaugedCauchy_eventuallyEq_logarithmicPart hLp (-1) hz).symm
  · have hΩ : ∀ᶠ w : ℂ in 𝓝 z, -w ∈ slitPlane :=
      (isOpen_slitPlane.preimage continuous_neg).mem_nhds hz
    filter_upwards [hΩ] with w hw
    have h := gaugedCauchy_neg_one_sub_one hLp hw
    rw [hEig w, gaugedCauchy_eq_logarithmicPart hLp (-1) hw] at h
    linear_combination h

theorem hasDerivAt_quadraticPhase (s : ℝ) (z : ℂ) :
    HasDerivAt (quadraticPhase s)
      ((2 * (s : ℂ) * I * z) * quadraticPhase s z) z := by
  have hd := (((hasDerivAt_id z).pow 2).const_mul ((s : ℂ) * I)).cexp
  convert hd using 1
  · rfl
  · simp only [quadraticPhase, Pi.pow_apply, id_eq, mul_one]
    ring

/-- The quadratic exponential factors cancel from the Wronskian exactly. -/
theorem scalarWronskian_quadratic_gauge {F₁ F₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℂ F₁ z) (h₂ : DifferentiableAt ℂ F₂ z) :
    scalarWronskian (fun w => quadraticPhase 1 w * F₁ w)
        (fun w => quadraticPhase (-1) w * F₂ w) z =
      F₁ z * deriv F₂ z - F₂ z * deriv F₁ z - 4 * I * z * F₁ z * F₂ z := by
  have hd₁ := (hasDerivAt_quadraticPhase 1 z).fun_mul h₁.hasDerivAt
  have hd₂ := (hasDerivAt_quadraticPhase (-1) z).fun_mul h₂.hasDerivAt
  unfold scalarWronskian
  rw [hd₁.deriv, hd₂.deriv]
  push_cast
  calc
    _ = (quadraticPhase 1 z * quadraticPhase (-1) z) *
        (F₁ z * deriv F₂ z - F₂ z * deriv F₁ z - 4 * I * z * F₁ z * F₂ z) := by ring
    _ = _ := by rw [quadraticPhase_mul_neg]; simp

end ComplexAnalysis

end BrackenMelloy
