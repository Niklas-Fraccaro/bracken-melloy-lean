module

public import BrackenMelloy.Localization.ShiftedSymbols
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Horizontal contour deformation with explicitly vanishing vertical sides -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace BrackenMelloy

/-- A two-sided infinite horizontal contour deformation, deduced from
finite rectangles. The two vertical-side hypotheses state exactly the
limits that must be checked for a concrete integrand. -/
theorem integral_horizontal_shift_eq
    {f : ℂ → ℂ} {a b : ℝ} (hf : Differentiable ℂ f)
    (ha : Integrable (fun x : ℝ ↦ f ((x : ℂ) + (a : ℂ) * Complex.I)))
    (hb : Integrable (fun x : ℝ ↦ f ((x : ℂ) + (b : ℂ) * Complex.I)))
    (hleft : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in a..b,
      f (-(R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0))
    (hright : Tendsto (fun R : ℝ ↦ ∫ y : ℝ in a..b,
      f ((R : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0)) :
    (∫ x : ℝ, f ((x : ℂ) + (a : ℂ) * Complex.I)) =
      ∫ x : ℝ, f ((x : ℂ) + (b : ℂ) * Complex.I) := by
  have hfinite (R : ℝ) :
      (∫ x : ℝ in -R..R, f ((x : ℂ) + (a : ℂ) * Complex.I)) -
      (∫ x : ℝ in -R..R, f ((x : ℂ) + (b : ℂ) * Complex.I)) +
      Complex.I * (∫ y : ℝ in a..b, f ((R : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ in a..b, f (-(R : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    simpa using Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      (-(R : ℂ) + (a : ℂ) * Complex.I) ((R : ℂ) + (b : ℂ) * Complex.I)
      hf.differentiableOn
  have hla := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlb := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hla.sub hlb).add (hright.const_mul Complex.I)).sub
    (hleft.const_mul Complex.I)
  simp only [id_eq, hfinite, mul_zero, add_zero, sub_zero] at hlim
  have hzero := tendsto_nhds_unique hlim
    (show Tendsto (fun _ : ℝ ↦ (0 : ℂ)) atTop (𝓝 0) from tendsto_const_nhds)
  exact sub_eq_zero.mp hzero

end BrackenMelloy
