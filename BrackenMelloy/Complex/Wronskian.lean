module

public import BrackenMelloy.Complex.WeightedMaximum
public import BrackenMelloy.Complex.LogarithmicObstruction
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Scalar Wronskians and cancellation of the logarithmic term

The logarithmic Cauchy-transform representation has the form
`G = A - a * f * log(-z)`, where `A` and `f` are entire.  The logarithm cancels
from `f * G' - f' * G`, leaving only a simple pole.  If `f 0 = 0`, `dslope`
gives an explicit entire extension, without a removable-singularity argument.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology

namespace BrackenMelloy

namespace ComplexAnalysis

/-- The two-column Wronskian, written using scalar products. -/
def scalarWronskian (G₁ G₂ : ℂ → ℂ) (z : ℂ) : ℂ :=
  G₁ z * deriv G₂ z - G₂ z * deriv G₁ z

/-- The scalar form of the determinant identity used after `G₁ - G₂ = c f`. -/
theorem scalarWronskian_self_sub {f G : ℂ → ℂ} {z : ℂ} (c : ℂ)
    (hf : DifferentiableAt ℂ f z) (hG : DifferentiableAt ℂ G z) :
    scalarWronskian G (fun w => G w - c * f w) z =
      c * (f z * deriv G z - deriv f z * G z) := by
  have hd := hG.hasDerivAt.fun_sub (HasDerivAt.const_mul c hf.hasDerivAt)
  unfold scalarWronskian
  rw [hd.deriv]
  ring

/-- The branch cut of `log(-z)` is the nonnegative real axis. -/
theorem hasDerivAt_log_neg {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ => Complex.log (-w)) z⁻¹ z := by
  simpa using (hasDerivAt_id z).neg.clog hz

/-- A function represented as an entire part minus a logarithmic part. -/
def logarithmicPart (a : ℂ) (f A : ℂ → ℂ) (z : ℂ) : ℂ :=
  A z - a * f z * Complex.log (-z)

theorem hasDerivAt_logarithmicPart {a : ℂ} {f A : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hA : DifferentiableAt ℂ A z)
    (hz : -z ∈ Complex.slitPlane) :
    HasDerivAt (logarithmicPart a f A)
      (deriv A z - (a * deriv f z * Complex.log (-z) + a * f z * z⁻¹)) z := by
  exact hA.hasDerivAt.sub
    ((HasDerivAt.const_mul a hf.hasDerivAt).mul (hasDerivAt_log_neg hz))

/-- Exact cancellation of the logarithm in the scalar Wronskian expression. -/
theorem logarithmic_wronskian_cancellation {a : ℂ} {f A : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hA : DifferentiableAt ℂ A z)
    (hz : -z ∈ Complex.slitPlane) :
    f z * deriv (logarithmicPart a f A) z -
        deriv f z * logarithmicPart a f A z =
      f z * deriv A z - deriv f z * A z - (a * z⁻¹) * (f z) ^ 2 := by
  rw [(hasDerivAt_logarithmicPart hf hA hz).deriv]
  unfold logarithmicPart
  ring

/-- An explicit entire extension of the Wronskian under the hypothesis `f 0 = 0`.
The formula itself is defined for all functions, so the extension needs no
choice of values at the origin. -/
def regularizedWronskian (a c : ℂ) (f A : ℂ → ℂ) (z : ℂ) : ℂ :=
  c * (f z * deriv A z - deriv f z * A z - a * f z * dslope f 0 z)

/-- Entirety follows directly from the analytic divided-difference theorem. -/
theorem differentiable_regularizedWronskian {f A : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hA : Differentiable ℂ A) (a c : ℂ) :
    Differentiable ℂ (regularizedWronskian a c f A) := by
  have hds : Differentiable ℂ (dslope f 0) :=
    fun z => ((hf.analyticAt z).dslope 0).differentiableAt
  exact (((hf.mul hA.deriv).sub (hf.deriv.mul hA)).sub
    ((hf.const_mul a).mul hds)).const_mul c

/-- Away from zero, the explicit extension has the expected simple-pole formula. -/
theorem regularizedWronskian_eq {a c : ℂ} {f A : ℂ → ℂ} {z : ℂ}
    (hf0 : f 0 = 0) (hz : z ≠ 0) :
    regularizedWronskian a c f A z =
      c * (f z * deriv A z - deriv f z * A z - (a * z⁻¹) * (f z) ^ 2) := by
  simp only [regularizedWronskian, dslope_of_ne _ hz, slope, vsub_eq_sub, sub_zero, hf0,
    smul_eq_mul]
  ring

/-- The explicit extension agrees with the actual scalar Wronskian on the slit plane. -/
theorem regularizedWronskian_eq_scalarWronskian {a c : ℂ} {f A : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hA : DifferentiableAt ℂ A z)
    (hf0 : f 0 = 0) (hz : -z ∈ Complex.slitPlane) :
    regularizedWronskian a c f A z =
      scalarWronskian (logarithmicPart a f A)
        (fun w => logarithmicPart a f A w - c * f w) z := by
  have hz0 : z ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hz)
  rw [scalarWronskian_self_sub c hf
    (hasDerivAt_logarithmicPart hf hA hz).differentiableAt]
  rw [logarithmic_wronskian_cancellation hf hA hz, regularizedWronskian_eq hf0 hz0]

/-- If the entire function `f` is nonzero and vanishes at the origin, the
regularized Wronskian cannot vanish identically when both coefficients are nonzero. -/
theorem regularizedWronskian_ne_zero {f A : ℂ → ℂ} {a c : ℂ}
    (hf : Differentiable ℂ f) (hA : Differentiable ℂ A)
    (hnonzero : f ≠ 0) (hf0 : f 0 = 0) (ha : a ≠ 0) (hc : c ≠ 0) :
    regularizedWronskian a c f A ≠ 0 := by
  intro hzero
  apply no_entire_wronskian_simple_pole hf hA hnonzero ha
  intro z hz
  have hw : c * (f z * deriv A z - deriv f z * A z - (a * z⁻¹) * (f z) ^ 2) = 0 := by
    simpa only [regularizedWronskian_eq hf0 hz, Pi.zero_apply] using congrFun hzero z
  have hinner := (mul_eq_zero.mp hw).resolve_left hc
  calc
    deriv A z * f z - A z * deriv f z = f z * deriv A z - deriv f z * A z := by ring
    _ = (a * z⁻¹) * (f z) ^ 2 := sub_eq_zero.mp hinner

/-- The abstract analytic end of the nonvanishing proof.  The two estimate
hypotheses are needed only under the contradiction hypothesis `f 0 = 0`.
They must be proved from the actual Cauchy transforms in the operator application. -/
theorem origin_ne_zero_of_regularizedWronskian_estimates
    {f A : ℂ → ℂ} {a c : ℂ} {C : ℝ}
    (hf : Differentiable ℂ f) (hA : Differentiable ℂ A)
    (hnonzero : f ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0) (hC : 0 ≤ C)
    (hbound : f 0 = 0 → ∀ z : ℂ, z.im ≠ 0 →
      z.im ^ 2 * ‖regularizedWronskian a c f A z‖ ≤ C * (1 + ‖z‖ * |z.im|))
    (hlim : f 0 = 0 → Tendsto
      (fun R : ℝ => regularizedWronskian a c f A ((R : ℂ) * I)) atTop (𝓝 0)) :
    f 0 ≠ 0 := by
  intro hf0
  exact regularizedWronskian_ne_zero hf hA hnonzero hf0 ha hc
    (eq_zero_of_weighted_im_growth_of_tendsto
      (differentiable_regularizedWronskian hf hA a c) hC (hbound hf0) (hlim hf0))

end ComplexAnalysis

end BrackenMelloy
