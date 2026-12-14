module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-!
# Entire parameter integrals from local norm domination

This file proves the parameter-integral theorem needed for both the
Bracken–Melloy kernel and the regularized Cauchy transform.  The assumptions
refer only to entire slices, measurable slices in the integration variable,
and an integrable norm majorant on each disc.  Derivative measurability is
proved from difference quotients; Cauchy's estimate supplies the derivative
majorant. No additional differentiability assumption is hidden in the API.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology MeasureTheory

namespace BrackenMelloy

namespace ComplexAnalysis

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Derivatives of a measurable family are measurable in the parameter,
provided every slice is differentiable at the point in question. -/
theorem aestronglyMeasurable_parametric_deriv {F : ℂ → α → ℂ} {z : ℂ}
    (hmeas : ∀ w : ℂ, AEStronglyMeasurable (F w) μ)
    (hdiff : ∀ a : α, DifferentiableAt ℂ (fun w => F w a) z) :
    AEStronglyMeasurable (fun a => deriv (fun w => F w a) z) μ := by
  let t : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1)
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    apply Filter.Eventually.of_forall
    intro n
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    dsimp [t]
    apply one_div_ne_zero
    exact_mod_cast Nat.succ_ne_zero n
  let S : ℕ → α → ℂ := fun n a => (t n)⁻¹ * (F (z + t n) a - F z a)
  apply aestronglyMeasurable_of_tendsto_ae (f := S) atTop
  · intro n
    exact ((hmeas (z + t n)).sub (hmeas z)).const_mul ((t n)⁻¹)
  · apply Filter.Eventually.of_forall
    intro a
    simpa only [S, Function.comp_def, smul_eq_mul] using
      ((hdiff a).hasDerivAt.tendsto_slope_zero.comp ht)

/-- Differentiation under an integral of entire functions using only an
integrable norm majorant on each centred disc. The derivative integral is
also proved to be integrable. -/
theorem hasDerivAt_integral_of_entire_of_locally_dominated {F : ℂ → α → ℂ}
    (hentire : ∀ a : α, Differentiable ℂ (fun z => F z a))
    (hmeas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ)
    (hdom : ∀ R : ℝ, 0 ≤ R → ∃ bound : α → ℝ,
      Integrable bound μ ∧ ∀ᵐ a ∂μ, ∀ z : ℂ, ‖z‖ ≤ R → ‖F z a‖ ≤ bound a)
    (z₀ : ℂ) :
    Integrable (fun a => deriv (fun z => F z a) z₀) μ ∧
      HasDerivAt (fun z => ∫ a, F z a ∂μ)
        (∫ a, deriv (fun z => F z a) z₀ ∂μ) z₀ := by
  obtain ⟨bound, hbound_int, hbound⟩ := hdom (‖z₀‖ + 2) (by positivity)
  have hF_int : Integrable (F z₀) μ := by
    apply hbound_int.mono' (hmeas z₀)
    filter_upwards [hbound] with a ha
    exact ha z₀ (by linarith)
  have hderiv_bound : ∀ᵐ a ∂μ, ∀ z ∈ ball z₀ 1,
      ‖deriv (fun w => F w a) z‖ ≤ bound a := by
    filter_upwards [hbound] with a ha
    intro z hz
    have hCauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := fun w => F w a) (c := z) (R := 1) (C := bound a)
      zero_lt_one (hentire a).diffContOnCl (fun w hw => ?_)
    · simpa only [div_one] using hCauchy
    · apply ha w
      have hx : ‖z - z₀‖ < 1 := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hz
      have hw' : ‖w - z‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_eq_norm] using hw
      have h₁ := norm_le_norm_sub_add w z
      have h₂ := norm_le_norm_sub_add z z₀
      linarith
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun z a => deriv (fun w => F w a) z)
    (s := ball z₀ 1) (bound := bound)
    (ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall hmeas)
    hF_int (aestronglyMeasurable_parametric_deriv hmeas (fun a => hentire a z₀))
    hderiv_bound hbound_int
    (Filter.Eventually.of_forall (fun a z _ => (hentire a z).hasDerivAt))

/-- An integral of entire slices with local integrable norm domination is entire. -/
theorem differentiable_integral_of_entire_of_locally_dominated {F : ℂ → α → ℂ}
    (hentire : ∀ a : α, Differentiable ℂ (fun z => F z a))
    (hmeas : ∀ z : ℂ, AEStronglyMeasurable (F z) μ)
    (hdom : ∀ R : ℝ, 0 ≤ R → ∃ bound : α → ℝ,
      Integrable bound μ ∧ ∀ᵐ a ∂μ, ∀ z : ℂ, ‖z‖ ≤ R → ‖F z a‖ ≤ bound a) :
    Differentiable ℂ (fun z => ∫ a, F z a ∂μ) := by
  intro z
  exact (hasDerivAt_integral_of_entire_of_locally_dominated hentire hmeas hdom z).2.differentiableAt

end ComplexAnalysis

end BrackenMelloy
