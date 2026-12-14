module

public import BrackenMelloy.Complex.OscillatoryCauchy
public import BrackenMelloy.Complex.CauchyBounds
public import BrackenMelloy.Complex.CauchyLimit

/-!
# Estimates for the actual oscillatory Cauchy Wronskian

The squared Cauchy–Schwarz bounds avoid introducing square roots until the
limit at imaginary infinity. Constants are chosen for a short proof rather
than sharpness.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology MeasureTheory

namespace BrackenMelloy.ComplexAnalysis

def cauchyL2Bound (f : ℂ → ℂ) : ℝ :=
  ‖(2 * Real.pi * I)⁻¹‖ ^ 2 * Real.pi *
    (∫ q : ℝ, ‖f (q : ℂ)‖ ^ 2 ∂halfLineMeasure)

lemma cauchyL2Bound_nonneg (f : ℂ → ℂ) : 0 ≤ cauchyL2Bound f := by
  unfold cauchyL2Bound
  exact mul_nonneg (mul_nonneg (sq_nonneg _) Real.pi_pos.le)
    (integral_nonneg fun _ => sq_nonneg _)

theorem hasDerivAt_cauchyTransform {h : ℂ → ℂ}
    (hLp : MemLp (fun q : ℝ => h (q : ℂ)) 2 halfLineMeasure)
    {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (cauchyTransform h)
      ((2 * Real.pi * I)⁻¹ *
        ∫ q : ℝ, ((q : ℂ) - z)⁻¹ ^ 2 * h (q : ℂ) ∂halfLineMeasure) z :=
  (hasDerivAt_cauchyIntegral hLp hz).const_mul ((2 * Real.pi * I)⁻¹)

theorem norm_cauchyTransform_sq_le {h : ℂ → ℂ}
    (hLp : MemLp (fun q : ℝ => h (q : ℂ)) 2 halfLineMeasure)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖cauchyTransform h z‖ ^ 2 ≤ cauchyL2Bound h / |z.im| := by
  rw [cauchyTransform, norm_mul, mul_pow]
  calc
    _ ≤ ‖(2 * Real.pi * I)⁻¹‖ ^ 2 *
        ((Real.pi / |z.im|) * (∫ q : ℝ, ‖h (q : ℂ)‖ ^ 2 ∂halfLineMeasure)) :=
      mul_le_mul_of_nonneg_left (norm_cauchyIntegral_sq_le hLp hz) (sq_nonneg _)
    _ = _ := by unfold cauchyL2Bound; ring

theorem norm_deriv_cauchyTransform_sq_le {h : ℂ → ℂ}
    (hLp : MemLp (fun q : ℝ => h (q : ℂ)) 2 halfLineMeasure)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖deriv (cauchyTransform h) z‖ ^ 2 ≤ cauchyL2Bound h / |z.im| ^ 3 := by
  rw [(hasDerivAt_cauchyTransform hLp hz).deriv, norm_mul, mul_pow]
  calc
    _ ≤ ‖(2 * Real.pi * I)⁻¹‖ ^ 2 *
        ((Real.pi / |z.im| ^ 3) * (∫ q : ℝ, ‖h (q : ℂ)‖ ^ 2 ∂halfLineMeasure)) :=
      mul_le_mul_of_nonneg_left (norm_cauchyDerivativeIntegral_sq_le hLp hz) (sq_nonneg _)
    _ = _ := by unfold cauchyL2Bound; ring

@[simp] theorem cauchyL2Bound_oscillatoryDensity (s : ℝ) (f : ℂ → ℂ) :
    cauchyL2Bound (oscillatoryDensity s f) = cauchyL2Bound f := by
  simp [cauchyL2Bound]

lemma sub_neg_mem_slitPlane_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    -z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  right
  simpa using hz

theorem gaugedWronskian_eq {f : ℂ → ℂ}
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure)
    {z : ℂ} (hz : z.im ≠ 0) :
    scalarWronskian (gaugedCauchy (-1) f) (gaugedCauchy 1 f) z =
      cauchyTransform (oscillatoryDensity (-1) f) z *
        deriv (cauchyTransform (oscillatoryDensity 1 f)) z -
      cauchyTransform (oscillatoryDensity 1 f) z *
        deriv (cauchyTransform (oscillatoryDensity (-1) f)) z -
      4 * I * z * cauchyTransform (oscillatoryDensity (-1) f) z *
        cauchyTransform (oscillatoryDensity 1 f) z := by
  unfold gaugedCauchy
  rw [neg_neg]
  exact scalarWronskian_quadratic_gauge
      (hasDerivAt_cauchyTransform (memLp_oscillatoryDensity hLp (-1)) hz).differentiableAt
      (hasDerivAt_cauchyTransform (memLp_oscillatoryDensity hLp 1) hz).differentiableAt

lemma norm_wronskianExpression_le (z F₁ F₂ D₁ D₂ : ℂ) :
    ‖F₁ * D₂ - F₂ * D₁ - 4 * I * z * F₁ * F₂‖ ≤
      ‖F₁‖ * ‖D₂‖ + ‖F₂‖ * ‖D₁‖ + 4 * ‖z‖ * ‖F₁‖ * ‖F₂‖ := by
  calc
    _ ≤ ‖F₁ * D₂ - F₂ * D₁‖ + ‖4 * I * z * F₁ * F₂‖ := norm_sub_le _ _
    _ ≤ (‖F₁ * D₂‖ + ‖F₂ * D₁‖) + ‖4 * I * z * F₁ * F₂‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ = _ := by simp

/-- Multiplying squared Cauchy–Schwarz estimates is enough to control a
product, with no square-root arithmetic. -/
lemma weighted_product_le {x d t B : ℝ}
    (_hx : 0 ≤ x) (_hd : 0 ≤ d) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (h₁ : x ^ 2 * t ≤ B) (h₂ : d ^ 2 * t ^ 3 ≤ B) :
    t ^ 2 * x * d ≤ B := by
  have hmul := mul_le_mul h₁ h₂ (by positivity : 0 ≤ d ^ 2 * t ^ 3) hB
  have hsq : (t ^ 2 * x * d) ^ 2 ≤ B ^ 2 := by nlinarith [hmul]
  nlinarith [sq_nonneg (t ^ 2 * x * d - B)]

lemma weighted_product_same_le {x y t B : ℝ}
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (h₁ : x ^ 2 * t ≤ B) (h₂ : y ^ 2 * t ≤ B) :
    t * x * y ≤ B := by
  have hmul := mul_le_mul h₁ h₂ (by positivity : 0 ≤ y ^ 2 * t) hB
  have hsq : (t * x * y) ^ 2 ≤ B ^ 2 := by nlinarith [hmul]
  nlinarith [sq_nonneg (t * x * y - B)]

theorem weighted_gaugedWronskian_bound {f : ℂ → ℂ}
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure)
    {z : ℂ} (hz : z.im ≠ 0) :
    z.im ^ 2 * ‖scalarWronskian (gaugedCauchy (-1) f) (gaugedCauchy 1 f) z‖ ≤
      (4 * cauchyL2Bound f) * (1 + ‖z‖ * |z.im|) := by
  let F₁ := cauchyTransform (oscillatoryDensity (-1) f)
  let F₂ := cauchyTransform (oscillatoryDensity 1 f)
  let t := |z.im|
  let B := cauchyL2Bound f
  have ht : 0 < t := abs_pos.mpr hz
  have hB : 0 ≤ B := cauchyL2Bound_nonneg f
  have hF (s : ℝ) :
      ‖cauchyTransform (oscillatoryDensity s f) z‖ ^ 2 * t ≤ B := by
    apply (le_div_iff₀ ht).mp
    simpa only [cauchyL2Bound_oscillatoryDensity] using
      norm_cauchyTransform_sq_le (memLp_oscillatoryDensity hLp s) hz
  have hD (s : ℝ) :
      ‖deriv (cauchyTransform (oscillatoryDensity s f)) z‖ ^ 2 * t ^ 3 ≤ B := by
    apply (le_div_iff₀ (pow_pos ht 3)).mp
    simpa only [cauchyL2Bound_oscillatoryDensity] using
      norm_deriv_cauchyTransform_sq_le (memLp_oscillatoryDensity hLp s) hz
  have h₁ := weighted_product_le (norm_nonneg (F₁ z))
    (norm_nonneg (deriv F₂ z)) ht.le hB (hF (-1)) (hD 1)
  have h₂ := weighted_product_le (norm_nonneg (F₂ z))
    (norm_nonneg (deriv F₁ z)) ht.le hB (hF 1) (hD (-1))
  have h₃ := weighted_product_same_le (norm_nonneg (F₁ z))
    (norm_nonneg (F₂ z)) ht.le hB (hF (-1)) (hF 1)
  rw [gaugedWronskian_eq hLp hz, ← sq_abs]
  change t ^ 2 * ‖F₁ z * deriv F₂ z - F₂ z * deriv F₁ z -
    4 * I * z * F₁ z * F₂ z‖ ≤ 4 * B * (1 + ‖z‖ * t)
  apply (mul_le_mul_of_nonneg_left
    (norm_wronskianExpression_le z (F₁ z) (F₂ z) (deriv F₁ z) (deriv F₂ z))
    (sq_nonneg t)).trans
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4 * ‖z‖ * t)
  nlinarith

theorem tendsto_sqrt_mul_cauchyTransform {h : ℂ → ℂ}
    (hLp : MemLp (fun q : ℝ => h (q : ℂ)) 2 halfLineMeasure) :
    Tendsto (fun R : ℝ => (Real.sqrt R : ℂ) *
      cauchyTransform h ((R : ℂ) * I)) atTop (𝓝 0) := by
  let v : H := MemLp.toLp (fun q : ℝ => h (q : ℂ)) hLp
  have hlim : Tendsto (fun R : ℝ => (2 * Real.pi * I)⁻¹ *
      ((Real.sqrt R : ℂ) *
        ∫ q : ℝ, v q / ((q : ℂ) - (R : ℂ) * I) ∂halfLineMeasure)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_sqrt_mul_cauchyIntegral v).const_mul ((2 * Real.pi * I)⁻¹)
  apply hlim.congr'
  apply Eventually.of_forall
  intro R
  dsimp only
  have hi : (∫ q : ℝ, v q / ((q : ℂ) - (R : ℂ) * I) ∂halfLineMeasure) =
      ∫ q : ℝ, h (q : ℂ) / ((q : ℂ) - (R : ℂ) * I) ∂halfLineMeasure := by
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with q hq
    rw [show v q = h (q : ℂ) from hq]
  rw [hi, cauchyTransform]
  ring

lemma norm_sqrt_mul_product {R : ℝ} (hR : 0 ≤ R) (u v : ℂ) :
    ‖(Real.sqrt R : ℂ) * u‖ * ‖(Real.sqrt R : ℂ) * v‖ = R * ‖u‖ * ‖v‖ := by
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg R)]
  calc
    _ = (Real.sqrt R) ^ 2 * ‖u‖ * ‖v‖ := by ring
    _ = _ := by rw [Real.sq_sqrt hR]

theorem norm_gaugedWronskian_imag_le {f : ℂ → ℂ}
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure)
    {R : ℝ} (hR : 0 < R) :
    ‖scalarWronskian (gaugedCauchy (-1) f) (gaugedCauchy 1 f) ((R : ℂ) * I)‖ ≤
      2 * cauchyL2Bound f / R ^ 2 +
      4 * ‖(Real.sqrt R : ℂ) *
          cauchyTransform (oscillatoryDensity (-1) f) ((R : ℂ) * I)‖ *
        ‖(Real.sqrt R : ℂ) *
          cauchyTransform (oscillatoryDensity 1 f) ((R : ℂ) * I)‖ := by
  let z : ℂ := (R : ℂ) * I
  let F₁ := cauchyTransform (oscillatoryDensity (-1) f)
  let F₂ := cauchyTransform (oscillatoryDensity 1 f)
  let B := cauchyL2Bound f
  have him : z.im = R := by simp [z]
  have hz : z.im ≠ 0 := by rw [him]; exact hR.ne'
  have hnz : ‖z‖ = R := by simp [z, abs_of_pos hR]
  have hB : 0 ≤ B := cauchyL2Bound_nonneg f
  have hF (s : ℝ) :
      ‖cauchyTransform (oscillatoryDensity s f) z‖ ^ 2 * R ≤ B := by
    apply (le_div_iff₀ hR).mp
    simpa only [cauchyL2Bound_oscillatoryDensity, him, abs_of_pos hR] using
      norm_cauchyTransform_sq_le (memLp_oscillatoryDensity hLp s) hz
  have hD (s : ℝ) :
      ‖deriv (cauchyTransform (oscillatoryDensity s f)) z‖ ^ 2 * R ^ 3 ≤ B := by
    apply (le_div_iff₀ (pow_pos hR 3)).mp
    simpa only [cauchyL2Bound_oscillatoryDensity, him, abs_of_pos hR] using
      norm_deriv_cauchyTransform_sq_le (memLp_oscillatoryDensity hLp s) hz
  have h₁ : ‖F₁ z‖ * ‖deriv F₂ z‖ ≤ B / R ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
    have h := weighted_product_le (norm_nonneg (F₁ z))
      (norm_nonneg (deriv F₂ z)) hR.le hB (hF (-1)) (hD 1)
    nlinarith
  have h₂ : ‖F₂ z‖ * ‖deriv F₁ z‖ ≤ B / R ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
    have h := weighted_product_le (norm_nonneg (F₂ z))
      (norm_nonneg (deriv F₁ z)) hR.le hB (hF 1) (hD (-1))
    nlinarith
  change ‖scalarWronskian (gaugedCauchy (-1) f) (gaugedCauchy 1 f) z‖ ≤
    2 * B / R ^ 2 + 4 * ‖(Real.sqrt R : ℂ) * F₁ z‖ * ‖(Real.sqrt R : ℂ) * F₂ z‖
  rw [mul_assoc 4, norm_sqrt_mul_product hR.le]
  rw [gaugedWronskian_eq hLp hz]
  apply (norm_wronskianExpression_le z (F₁ z) (F₂ z) (deriv F₁ z) (deriv F₂ z)).trans
  rw [hnz]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  nlinarith

/-- The Wronskian tends to zero on the positive imaginary axis. -/
theorem tendsto_gaugedWronskian_imag {f : ℂ → ℂ}
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure) :
    Tendsto (fun R : ℝ =>
      scalarWronskian (gaugedCauchy (-1) f) (gaugedCauchy 1 f) ((R : ℂ) * I))
      atTop (𝓝 0) := by
  have h₁ := (tendsto_sqrt_mul_cauchyTransform (memLp_oscillatoryDensity hLp (-1))).norm
  have h₂ := (tendsto_sqrt_mul_cauchyTransform (memLp_oscillatoryDensity hLp 1)).norm
  have hprod : Tendsto (fun R : ℝ =>
      4 * ‖(Real.sqrt R : ℂ) * cauchyTransform (oscillatoryDensity (-1) f) ((R : ℂ) * I)‖ *
        ‖(Real.sqrt R : ℂ) * cauchyTransform (oscillatoryDensity 1 f) ((R : ℂ) * I)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero, zero_mul, mul_zero] using (h₁.const_mul 4).mul h₂
  have hinv : Tendsto (fun R : ℝ => 2 * cauchyL2Bound f / R ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, ← inv_pow] using
      ((tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0)).pow 2).const_mul
        (2 * cauchyL2Bound f)
  apply squeeze_zero_norm' _ (by simpa only [zero_add] using hinv.add hprod)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact norm_gaugedWronskian_imag_le hLp hR

/-- Nonvanishing at the origin for an actual entire `L²` eigenfunction of
the Bracken–Melloy kernel. The coefficient need only be nonzero. -/
theorem origin_ne_zero_of_kernel_eigenfunction {f : ℂ → ℂ} {c : ℂ}
    (hf : Differentiable ℂ f)
    (hLp : MemLp (fun q : ℝ => f (q : ℂ)) 2 halfLineMeasure)
    (hEig : ∀ z : ℂ,
      (∫ q : ℝ, kernelComplex z q * f (q : ℂ) ∂halfLineMeasure) = c * f z)
    (hnonzero : f ≠ 0) (hc : c ≠ 0) : f 0 ≠ 0 := by
  apply origin_ne_zero_of_regularizedWronskian_estimates hf
    (differentiable_gaugedRegularizedCauchy hf hLp (-1)) hnonzero
    (inv_ne_zero two_pi_I_ne_zero) hc
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (cauchyL2Bound_nonneg f))
  · intro hf0 z hz
    rw [regularizedWronskian_eq_gaugedWronskian hf hLp hEig hf0
      (sub_neg_mem_slitPlane_of_im_ne_zero hz)]
    exact weighted_gaugedWronskian_bound hLp hz
  · intro hf0
    apply (tendsto_gaugedWronskian_imag hLp).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hz : ((R : ℂ) * I).im ≠ 0 := by simpa using hR.ne'
    exact (regularizedWronskian_eq_gaugedWronskian hf hLp hEig hf0
      (sub_neg_mem_slitPlane_of_im_ne_zero hz)).symm

end BrackenMelloy.ComplexAnalysis
