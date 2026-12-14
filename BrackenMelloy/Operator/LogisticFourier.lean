module

public import BrackenMelloy.Operator.Multipliers
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fourier analysis of the logistic derivative

The bounded symbol itself is not integrable. Its derivative is integrable,
and the substitution `u = sigmoid x` evaluates its Fourier integral by the
Beta function. This supplies a route to the oscillatory kernel using ordinary
integration by parts, without introducing a principal-value transform.
-/

@[expose] public section

noncomputable section

namespace BrackenMelloy

open MeasureTheory Set Real Complex
open scoped ENNReal FourierTransform

/-- The derivative of the unscaled logistic function. -/
def logisticDensity (x : ℝ) : ℝ := Real.sigmoid x * (1 - Real.sigmoid x)

theorem logisticDensity_pos (x : ℝ) : 0 < logisticDensity x :=
  mul_pos (Real.sigmoid_pos x) (sub_pos.mpr (Real.sigmoid_lt_one x))

theorem abs_sigmoid_mul_one_sub (x : ℝ) :
    |Real.sigmoid x * (1 - Real.sigmoid x)| = logisticDensity x :=
  abs_of_pos (logisticDensity_pos x)

theorem log_sigmoid_odds (x : ℝ) :
    Real.log (Real.sigmoid x) - Real.log (1 - Real.sigmoid x) = x := by
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
    Real.log_mul (Real.sigmoid_pos x).ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

def logisticBetaKernel (w : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ w * ((1 - u : ℝ) : ℂ) ^ (-w)

theorem logisticBetaKernel_sigmoid (w : ℂ) (x : ℝ) :
    logisticBetaKernel w (Real.sigmoid x) = Complex.exp (w * x) := by
  unfold logisticBetaKernel
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.sigmoid_pos x).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (sub_pos.mpr (Real.sigmoid_lt_one x)).ne'),
    ← Complex.exp_add, ← Complex.ofReal_log (Real.sigmoid_pos x).le,
    ← Complex.ofReal_log (sub_pos.mpr (Real.sigmoid_lt_one x)).le]
  congr 1
  calc
    (Real.log (Real.sigmoid x) : ℂ) * w + (Real.log (1 - Real.sigmoid x) : ℂ) * -w =
        w * ((Real.log (Real.sigmoid x) - Real.log (1 - Real.sigmoid x) : ℝ) : ℂ) := by
      push_cast
      ring
    _ = w * x := by rw [log_sigmoid_odds]

theorem logisticBetaKernel_eq_betaIntegrand (w : ℂ) (u : ℝ) :
    logisticBetaKernel w u =
      (u : ℂ) ^ ((1 + w) - 1) * (1 - (u : ℂ)) ^ ((1 - w) - 1) := by
  have hleft : (1 + w) - 1 = w := by ring
  have hright : (1 - w) - 1 = -w := by ring
  simp only [hleft, hright, logisticBetaKernel, Complex.ofReal_sub, Complex.ofReal_one]

/-- Logistic substitution turns its exponential moment into a Beta integral. -/
theorem integral_logisticDensity_exp (w : ℂ) :
    (∫ x : ℝ, (logisticDensity x : ℂ) * Complex.exp (w * x)) =
      Complex.betaIntegral (1 + w) (1 - w) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul
    (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt)
    Real.sigmoid_injective.injOn (logisticBetaKernel w)
  calc
    (∫ x : ℝ, (logisticDensity x : ℂ) * Complex.exp (w * x)) =
        ∫ u in Ioo 0 1, logisticBetaKernel w u := by
      simpa only [image_univ, Real.range_sigmoid, Measure.restrict_univ,
        abs_sigmoid_mul_one_sub,
        logisticBetaKernel_sigmoid, Complex.real_smul] using hsub.symm
    _ = Complex.betaIntegral (1 + w) (1 - w) := by
      simp only [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, logisticBetaKernel_eq_betaIntegrand]

theorem integrable_logisticDensity_exp (w : ℂ) (hl : -1 < w.re) (hu : w.re < 1) :
    Integrable (fun x : ℝ => (logisticDensity x : ℂ) * Complex.exp (w * x)) := by
  have hb := Complex.betaIntegral_convergent (u := 1 + w) (v := 1 - w)
    (by simpa using show 0 < 1 + w.re by linarith)
    (by simpa using sub_pos.mpr hu)
  have hb' : IntegrableOn (logisticBetaKernel w) (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    simpa only [← logisticBetaKernel_eq_betaIntegrand] using hb
  have hsub := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_sigmoid x).hasDerivWithinAt)
    Real.sigmoid_injective.injOn (logisticBetaKernel w)
  rw [image_univ, Real.range_sigmoid] at hsub
  simpa only [integrableOn_univ, abs_sigmoid_mul_one_sub,
    logisticBetaKernel_sigmoid, Complex.real_smul]
    using hsub.mp hb'

theorem integrable_logisticDensity : Integrable (fun x : ℝ => (logisticDensity x : ℂ)) := by
  simpa using integrable_logisticDensity_exp 0 (by norm_num) (by norm_num)

theorem integral_logisticDensity : (∫ x : ℝ, (logisticDensity x : ℂ)) = 1 := by
  simpa [Complex.betaIntegral_eval_one_right (u := 1) (by norm_num)] using
    integral_logisticDensity_exp 0

/-- The Gamma reflection formula evaluates the purely imaginary Beta parameters. -/
theorem betaIntegral_one_add_mul_I {y : ℝ} (hy : y ≠ 0) :
    Complex.betaIntegral (1 + (y : ℂ) * Complex.I) (1 - (y : ℂ) * Complex.I) =
      ((Real.pi * y / Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp) (by simp)]
  have hsum : (1 + (y : ℂ) * Complex.I) + (1 - (y : ℂ) * Complex.I) = 2 := by ring
  have hGammaTwo : Complex.Gamma 2 = 1 := by
    simp
  rw [hsum, hGammaTwo, div_one, add_comm 1 _,
    Complex.Gamma_add_one _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero),
    mul_assoc, Complex.Gamma_mul_Gamma_one_sub]
  rw [← mul_assoc, Complex.sin_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sinh]
  push_cast
  field_simp

theorem integral_logisticDensity_exp_mul_I {y : ℝ} (hy : y ≠ 0) :
    (∫ x : ℝ, (logisticDensity x : ℂ) * Complex.exp ((y : ℂ) * Complex.I * x)) =
      ((Real.pi * y / Real.sinh (Real.pi * y) : ℝ) : ℂ) := by
  rw [integral_logisticDensity_exp, betaIntegral_one_add_mul_I hy]

theorem aSymbol_eq_sigmoid (t : ℝ) :
    aSymbol t = Real.sigmoid (4 * Real.pi ^ 2 * t) := by
  simp only [aSymbol, Real.sigmoid_def, one_div]
  congr 3
  ring

/-- The derivative of the symbol in mathlib's native frequency variable. -/
def aSymbolDerivative (t : ℝ) : ℝ :=
  (4 * Real.pi ^ 2) * logisticDensity (4 * Real.pi ^ 2 * t)

theorem hasDerivAt_aSymbol (t : ℝ) : HasDerivAt aSymbol (aSymbolDerivative t) t := by
  have h := (Real.hasDerivAt_sigmoid (4 * Real.pi ^ 2 * t)).comp t
    ((hasDerivAt_id t).const_mul (4 * Real.pi ^ 2))
  have heq : aSymbol = fun x => Real.sigmoid (4 * Real.pi ^ 2 * x) := funext aSymbol_eq_sigmoid
  rw [heq]
  simpa only [one_mul, mul_one, Function.comp_def,
    aSymbolDerivative, logisticDensity, mul_comm] using h

theorem integrable_aSymbolDerivative : Integrable (fun t => (aSymbolDerivative t : ℂ)) := by
  have h := (integrable_logisticDensity.comp_mul_left'
    (show (4 * Real.pi ^ 2 : ℝ) ≠ 0 by positivity)).const_mul ((4 * Real.pi ^ 2 : ℝ) : ℂ)
  simpa only [aSymbolDerivative, Complex.ofReal_mul] using h

theorem integral_scaled_logisticDensity_exp {c : ℝ} (hc : 0 < c) (y : ℝ) :
    (∫ t : ℝ, ((c * logisticDensity (c * t) : ℝ) : ℂ) *
      Complex.exp ((y : ℂ) * Complex.I * t)) =
    ∫ x : ℝ, (logisticDensity x : ℂ) * Complex.exp (((y / c : ℝ) : ℂ) * Complex.I * x) := by
  let g : ℝ → ℂ := fun x => (logisticDensity x : ℂ) *
    Complex.exp (((y / c : ℝ) : ℂ) * Complex.I * x)
  have hfun : (fun t : ℝ => ((c * logisticDensity (c * t) : ℝ) : ℂ) *
      Complex.exp ((y : ℂ) * Complex.I * t)) = fun t => c • g (c * t) := by
    ext t
    simp only [g, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div]
    rw [← mul_assoc]
    congr 1
    congr 1
    field_simp
  rw [hfun, integral_smul, Measure.integral_comp_mul_left]
  rw [abs_of_pos (inv_pos.mpr hc), smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- The integrable logistic derivative has the hyperbolic Fourier kernel. -/
theorem fourier_aSymbolDerivative {s : ℝ} (hs : s ≠ 0) :
    𝓕 (fun t => (aSymbolDerivative t : ℂ)) s =
      ((s / (2 * Real.sinh (s / 2)) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hfun : (fun t : ℝ => Complex.exp ((-2 * Real.pi * t * s : ℝ) * Complex.I) •
      (aSymbolDerivative t : ℂ)) = fun t =>
      (((4 * Real.pi ^ 2) * logisticDensity ((4 * Real.pi ^ 2) * t) : ℝ) : ℂ) *
        Complex.exp (((-2 * Real.pi * s : ℝ) : ℂ) * Complex.I * t) := by
    ext t
    simp only [smul_eq_mul, aSymbolDerivative]
    rw [mul_comm]
    congr 1
    congr 1
    push_cast
    ring
  rw [hfun, integral_scaled_logisticDensity_exp (by positivity)]
  have hy : -2 * Real.pi * s / (4 * Real.pi ^ 2) ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hs) (by positivity)
  rw [integral_logisticDensity_exp_mul_I hy]
  have harg : Real.pi * (-2 * Real.pi * s / (4 * Real.pi ^ 2)) = -(s / 2) := by
    field_simp
    ring
  rw [harg, Real.sinh_neg, neg_div_neg_eq]
  congr 1
  ring

/-! ## Integration by parts against Schwartz functions -/

theorem integral_aSymbol_deriv (g : SchwartzMap ℝ ℂ) :
    (∫ t : ℝ, (aSymbol t : ℂ) * deriv g t) =
      -(∫ t : ℝ, (aSymbolDerivative t : ℂ) * g t) := by
  have hg' : Integrable (deriv g) := by
    exact (SchwartzMap.derivCLM ℂ ℂ g).integrable.congr
      (.of_forall fun t => SchwartzMap.derivCLM_apply ℂ g t)
  apply integral_mul_deriv_eq_deriv_mul_of_integrable
  · intro t _
    exact (hasDerivAt_aSymbol t).ofReal_comp
  · intro t _
    exact g.hasDerivAt t
  · exact hg'.mul_of_top_right memLp_aSymbol
  · exact integrable_aSymbolDerivative.mul_of_top_left (g.memLp_top volume)
  · exact g.integrable.mul_of_top_right memLp_aSymbol

theorem integral_aSymbolDerivative_fourier (g : SchwartzMap ℝ ℂ) :
    (∫ t : ℝ, (aSymbolDerivative t : ℂ) * 𝓕 g t) =
      ∫ x : ℝ, g x * 𝓕 (fun t => (aSymbolDerivative t : ℂ)) x := by
  simpa [mul_comm] using!
    VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner
      g.integrable integrable_aSymbolDerivative

theorem integral_aSymbol_deriv_fourier (g : SchwartzMap ℝ ℂ) :
    (∫ t : ℝ, (aSymbol t : ℂ) * deriv (⇑(𝓕 g : SchwartzMap ℝ ℂ)) t) =
      -(∫ x : ℝ, g x * 𝓕 (fun t => (aSymbolDerivative t : ℂ)) x) := by
  rw [integral_aSymbol_deriv, integral_aSymbolDerivative_fourier]

theorem integrable_id_smul_schwartz (g : SchwartzMap ℝ ℂ) :
    Integrable (fun x : ℝ => x • g x) := by
  apply (g.integrable_pow_mul volume 1).mono'
    (continuous_id.smul g.continuous).aestronglyMeasurable
  exact .of_forall fun x => by simp

/-- Multiplication by the coordinate transfers to a Fourier derivative. -/
theorem deriv_fourier_schwartz (g : SchwartzMap ℝ ℂ) :
    deriv (⇑(𝓕 g : SchwartzMap ℝ ℂ)) = fun t =>
      (-2 * (Real.pi : ℂ) * Complex.I) * 𝓕 (fun x : ℝ => (x : ℂ) * g x) t := by
  rw [SchwartzMap.fourier_coe, Real.deriv_fourier g.integrable (integrable_id_smul_schwartz g)]
  have hfun : (fun x : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * x) • g x) =
      (-2 * (Real.pi : ℂ) * Complex.I) • (fun x : ℝ => (x : ℂ) * g x) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hfun]
  exact VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ ℝ)
    (fun x : ℝ => (x : ℂ) * g x) (-2 * (Real.pi : ℂ) * Complex.I)

/-- The regular kernel identity for test functions of the form `x g(x)`.

The vanishing at zero cancels the singularity. The theorem uses only ordinary
Bochner integrals; the hyperbolic transform can be substituted by
`fourier_aSymbolDerivative` away from the single null point zero. -/
theorem integral_aSymbol_fourier_mul_id (g : SchwartzMap ℝ ℂ) :
    (2 * (Real.pi : ℂ) * Complex.I) *
        (∫ t : ℝ, (aSymbol t : ℂ) * 𝓕 (fun x : ℝ => (x : ℂ) * g x) t) =
      ∫ x : ℝ, g x * 𝓕 (fun t => (aSymbolDerivative t : ℂ)) x := by
  have h := integral_aSymbol_deriv_fourier g
  rw [deriv_fourier_schwartz] at h
  have hconst :
      (∫ t : ℝ, (aSymbol t : ℂ) *
          ((-2 * (Real.pi : ℂ) * Complex.I) * 𝓕 (fun x : ℝ => (x : ℂ) * g x) t)) =
        (-2 * (Real.pi : ℂ) * Complex.I) *
          (∫ t : ℝ, (aSymbol t : ℂ) * 𝓕 (fun x : ℝ => (x : ℂ) * g x) t) := by
    simp_rw [mul_left_comm (aSymbol _ : ℂ) (-2 * (Real.pi : ℂ) * Complex.I)]
    exact integral_const_mul _ _
  rw [hconst] at h
  linear_combination -h

/-- The off-diagonal inverse Fourier kernel of the logistic multiplier.
Its product with a test function vanishing at zero is an ordinary integrand. -/
def logisticKernel (x : ℝ) : ℂ :=
  -Complex.I / (4 * (Real.pi : ℂ) * (Real.sinh (x / 2) : ℂ))

/-- Cancellation of the diagonal singularity gives the logistic kernel
formula without principal values. -/
theorem integral_aSymbol_fourier_mul_id_eq_kernel (g : SchwartzMap ℝ ℂ) :
    (∫ t : ℝ, (aSymbol t : ℂ) * 𝓕 (fun x : ℝ => (x : ℂ) * g x) t) =
      ∫ x : ℝ, logisticKernel x * ((x : ℂ) * g x) := by
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  apply mul_left_cancel₀ hc
  rw [integral_aSymbol_fourier_mul_id, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
  rw [fourier_aSymbolDerivative hx]
  dsimp only [logisticKernel]
  push_cast
  field_simp
  simp [Complex.I_sq]
  ring

end BrackenMelloy
