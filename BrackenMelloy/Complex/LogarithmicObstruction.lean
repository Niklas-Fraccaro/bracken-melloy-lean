module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Tactic

/-!
# The obstruction to a single-valued primitive of `a / z`

A derivative on a circle has integral zero.  The integral of `a / z` on a
circle centred at zero is `2πia`, so it cannot be such a derivative when
`a ≠ 0`.  This is the final local contradiction in the regularized-Cauchy
version of the Bracken–Melloy simplicity argument.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology

namespace BrackenMelloy

namespace ComplexAnalysis

/-- No single-valued function differentiable at every point of a circle can
have derivative `a / z` there when `a` is nonzero. No hypothesis is made about
the function inside the circle. -/
theorem no_inverse_derivative_on_circle {g : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ≠ 0)
    (hderiv : ∀ z ∈ sphere (0 : ℂ) r, HasDerivAt g (a * z⁻¹) z) :
    False := by
  have hzero : (∮ z in C(0, r), a * z⁻¹) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr.le
      (fun z hz => (hderiv z hz).hasDerivWithinAt)
  have hinv : (∮ z : ℂ in C(0, r), z⁻¹) = 2 * Real.pi * I := by
    simpa only [sub_zero] using circleIntegral.integral_sub_center_inv (0 : ℂ) hr.ne'
  rw [circleIntegral.integral_const_mul, hinv] at hzero
  exact (mul_ne_zero ha Complex.two_pi_I_ne_zero) hzero

/-- A Wronskian identity with a nonzero simple-pole coefficient is impossible
on a circle on which its denominator does not vanish. This statement takes
the local derivative data directly, so it is independent of the construction
of the entire functions used in the paper. -/
theorem no_wronskian_simple_pole_on_circle
    {f A f' A' : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (ha : a ≠ 0)
    (hf : ∀ z ∈ sphere (0 : ℂ) r, HasDerivAt f (f' z) z)
    (hA : ∀ z ∈ sphere (0 : ℂ) r, HasDerivAt A (A' z) z)
    (hf_ne : ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0)
    (hidentity : ∀ z ∈ sphere (0 : ℂ) r,
      A' z * f z - A z * f' z = (a * z⁻¹) * (f z) ^ 2) :
    False := by
  apply no_inverse_derivative_on_circle (g := fun z => A z / f z) hr ha
  intro z hz
  have hquot := (hA z hz).fun_div (hf z hz) (hf_ne z hz)
  have hderiv : (A' z * f z - A z * f' z) / (f z) ^ 2 = a * z⁻¹ := by
    rw [hidentity z hz]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 (hf_ne z hz))
  simpa only [hderiv] using hquot

/-- A nonzero entire function is nonvanishing on a sufficiently small circle
centred at the origin. This includes the case where the origin is a zero. -/
theorem exists_circle_without_zeros {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnonzero : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ sphere (0 : ℂ) r, f z ≠ 0 := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  rcases (hf.analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exact (hnonzero (han.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hzero)).elim
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hne
    refine ⟨ε / 2, by positivity, ?_⟩
    intro z hz
    have hz_norm : ‖z‖ = ε / 2 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hz
    apply hsub
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right]
      linarith
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hz0
      have : ‖z‖ = 0 := by simp [hz0]
      linarith

/-- Two entire functions, with a nonzero denominator function, cannot satisfy
the simple-pole Wronskian identity on the punctured plane. -/
theorem no_entire_wronskian_simple_pole {f A : ℂ → ℂ} {a : ℂ}
    (hf : Differentiable ℂ f) (hA : Differentiable ℂ A)
    (hnonzero : f ≠ 0) (ha : a ≠ 0)
    (hidentity : ∀ z : ℂ, z ≠ 0 →
      deriv A z * f z - A z * deriv f z = (a * z⁻¹) * (f z) ^ 2) :
    False := by
  obtain ⟨r, hr, hf_ne⟩ := exists_circle_without_zeros hf hnonzero
  apply no_wronskian_simple_pole_on_circle hr ha
    (fun z _ => (hf z).hasDerivAt) (fun z _ => (hA z).hasDerivAt) hf_ne
  intro z hz
  apply hidentity z
  intro hz0
  have : (0 : ℝ) = r := by simpa [hz0, Metric.mem_sphere] using hz
  linarith

end ComplexAnalysis

end BrackenMelloy
