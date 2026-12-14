module

public import BrackenMelloy.Operator.Multipliers
public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! # Approximate eigenvectors and asymptotically orthogonal positive contractions -/

@[expose] public section

noncomputable section

open scoped ComplexOrder

namespace BrackenMelloy

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The elementary approximate-eigenvector implication, without invoking
Weyl's criterion or a general spectral theorem. -/
theorem mem_real_spectrum_of_unit_approximate_eigenvectors (A : E →L[ℂ] E) (c : ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ u : E, ‖u‖ = 1 ∧ ‖A u - (c : ℂ) • u‖ ≤ ε) :
    c ∈ spectrum ℝ A := by
  by_contra hnot
  obtain ⟨U, hU⟩ := spectrum.notMem_iff.mp hnot
  let R : E →L[ℂ] E := ↑U⁻¹
  have hleft : R * (algebraMap ℝ (E →L[ℂ] E) c - A) = 1 := by
    rw [← hU]
    exact U.inv_mul
  let ε : ℝ := (2 * (‖R‖ + 1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨u, hu, herr⟩ := happrox ε hε
  have hid := congrArg (fun T : E →L[ℂ] E => T u) hleft
  have hid' : R ((c : ℂ) • u - A u) = u := by
    simpa using hid
  have hbound : 1 ≤ ‖R‖ * ε := by
    calc
      1 = ‖R ((c : ℂ) • u - A u)‖ := by rw [hid', hu]
      _ ≤ ‖R‖ * ‖(c : ℂ) • u - A u‖ := R.le_opNorm _
      _ ≤ ‖R‖ * ε := mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using herr) (norm_nonneg _)
  have heq : (2 * (‖R‖ + 1)) * ε = 1 := by
    dsimp [ε]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg R]

/-- A small mixed product kills the second contraction on an approximate
eigenvector of the first, provided the cutoff is close to the identity there. -/
theorem second_contraction_bound
    (P Q T : E →L[ℂ] E) (a δ η τ : ℝ) (u : E)
    (ha : 0 < a) (hu : ‖u‖ = 1)
    (hQ : ‖Q‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    (hcross : ‖Q * T * P‖ ≤ δ)
    (hP : ‖P u - (a : ℂ) • u‖ ≤ η)
    (hcut : ‖(1 - T) u‖ ≤ τ) :
    ‖Q u‖ ≤ (δ + η + a * τ) / a := by
  have hQapply (v : E) : ‖Q v‖ ≤ ‖v‖ :=
    (Q.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right hQ (norm_nonneg v))
  have hTapply (v : E) : ‖T v‖ ≤ ‖v‖ :=
    (T.le_opNorm v).trans (by simpa using mul_le_mul_of_nonneg_right hT (norm_nonneg v))
  have hid : (a : ℂ) • Q u =
      (Q * T * P) u + Q (T ((a : ℂ) • u - P u)) +
        (a : ℂ) • Q ((1 - T) u) := by
    change (a : ℂ) • Q u = Q (T (P u)) + Q (T ((a : ℂ) • u - P u)) +
      (a : ℂ) • Q (u - T u)
    simp only [map_sub, map_smul, smul_sub]
    abel
  have h₁ : ‖(Q * T * P) u‖ ≤ δ := by
    calc
      _ ≤ ‖Q * T * P‖ * ‖u‖ := (Q * T * P).le_opNorm _
      _ ≤ δ := by rw [hu, mul_one]; exact hcross
  have h₂ : ‖Q (T ((a : ℂ) • u - P u))‖ ≤ η := by
    exact (hQapply _).trans ((hTapply _).trans (by simpa only [norm_sub_rev] using hP))
  have h₃ : ‖(a : ℂ) • Q ((1 - T) u)‖ ≤ a * τ := by
    rw [norm_smul, Complex.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left ((hQapply _).trans hcut) ha.le
  have hh : a * ‖Q u‖ ≤ δ + η + a * τ := by
    calc
      _ = ‖(a : ℂ) • Q u‖ := by rw [norm_smul, Complex.norm_of_nonneg ha.le]
      _ ≤ _ := by
        rw [hid]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hh)

end General

end BrackenMelloy
