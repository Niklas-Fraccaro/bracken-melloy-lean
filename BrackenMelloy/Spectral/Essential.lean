module

public import BrackenMelloy.Spectral.PositivePart
public import BrackenMelloy.Spectral.CompactEigenvalues
import Mathlib.Tactic.Linarith

/-!
# Isolation and the essential spectrum

The essential spectrum here follows the paper's definition: remove the
isolated eigenvalues of finite multiplicity from the ordinary real spectrum.
For selfadjoint operators the real spectrum is exactly the complex spectrum
viewed on the real axis.

The finite-eigenvalue theorem used below is the attributed ATLAS result in
`CompactEigenvalues.lean`. All deductions in this file are specific to the
present project and are independent of any Calkin-algebra infrastructure.
-/

@[expose] public section

noncomputable section

open Set Module
open scoped Topology InnerProductSpace

namespace BrackenMelloy.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

local notation "Op" => H →L[ℂ] H

/-- A spectral value separated from all other real spectral values by a
positive radius. -/
def IsIsolatedSpectralValue (B : Op) (c : ℝ) : Prop :=
  c ∈ spectrum ℝ B ∧
    ∃ r : ℝ, 0 < r ∧ ∀ d ∈ spectrum ℝ B, |d - c| < r → d = c

/-- The paper's discrete spectral points: isolated eigenvalues of finite
complex multiplicity. -/
def IsDiscreteSpectralValue (B : Op) (c : ℝ) : Prop :=
  IsIsolatedSpectralValue B c ∧
    Module.End.HasEigenvalue B.toLinearMap (c : ℂ) ∧
    FiniteDimensional ℂ (Module.End.eigenspace B.toLinearMap (c : ℂ))

/-- The essential spectrum, with the convention used in the paper. -/
def essentialSpectrum (B : Op) : Set ℝ :=
  {c | c ∈ spectrum ℝ B ∧ ¬ IsDiscreteSpectralValue B c}

/-- A positive spectral point of a compact selfadjoint operator is isolated. -/
theorem isolation_radius_of_compact
    {T : Op} (hT : IsSelfAdjoint T) (hcompact : IsCompactOperator T)
    {c : ℝ} (hc : 0 < c) (hmem : c ∈ spectrum ℝ T) :
    ∃ r : ℝ, 0 < r ∧ ∀ d ∈ spectrum ℝ T, |d - c| < r → d = c := by
  have hc2 : 0 < c / 2 := by linarith
  let s : Set ℂ :=
    {μ | Module.End.HasEigenvalue T.toLinearMap μ ∧ c / 2 ≤ ‖μ‖}
  have hs : s.Finite :=
    MathlibExt.Analysis.InnerProductSpace.CompactSelfAdjointFiniteEigenvalues.finite_eigenvalues_of_ge
      hT hcompact hc2
  have hc_eig : Module.End.HasEigenvalue T.toLinearMap (c : ℂ) :=
    (hcompact.hasEigenvalue_iff_mem_spectrum (Complex.ofReal_ne_zero.mpr hc.ne')).mpr
      (spectrum.algebraMap_mem ℂ hmem)
  have hcs : (c : ℂ) ∈ s := by
    refine ⟨hc_eig, ?_⟩
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] using
      (show c / 2 ≤ c by linarith)
  obtain ⟨r, hr, hball⟩ :=
    Metric.exists_ball_inter_eq_singleton_of_mem_discrete hs.isDiscrete hcs
  refine ⟨min (c / 2) r, lt_min hc2 hr, ?_⟩
  intro d hd hdist
  have hdclose : |d - c| < c / 2 := hdist.trans_le (min_le_left _ _)
  have hdlarge : c / 2 < d := by
    have := (abs_lt.mp hdclose).1
    linarith
  have hdpos : 0 < d := hc2.trans hdlarge
  have hds : (d : ℂ) ∈ s := by
    refine ⟨(hcompact.hasEigenvalue_iff_mem_spectrum
      (Complex.ofReal_ne_zero.mpr hdpos.ne')).mpr (spectrum.algebraMap_mem ℂ hd), ?_⟩
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdpos] using hdlarge.le
  have hdball : (d : ℂ) ∈ Metric.ball (c : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact hdist.trans_le (min_le_right _ _)
  have hd_singleton : (d : ℂ) ∈ ({(c : ℂ)} : Set ℂ) := by
    rw [← hball]
    exact ⟨hdball, hds⟩
  exact Complex.ofReal_injective (Set.mem_singleton_iff.mp hd_singleton)

/-- Compactness of the positive part suffices to isolate every positive
spectral value of the original operator. -/
theorem isolation_radius_of_compact_posPart
    {B : Op} (hB : IsSelfAdjoint B) (hcompact : IsCompactOperator (B⁺ : Op))
    {c : ℝ} (hc : 0 < c) (hmem : c ∈ spectrum ℝ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ d ∈ spectrum ℝ B, |d - c| < r → d = c := by
  obtain ⟨r, hr, hgap⟩ := isolation_radius_of_compact
    (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg B)) hcompact hc
    ((mem_spectrum_posPart_iff hB hc).mpr hmem)
  have hc2 : 0 < c / 2 := by linarith
  refine ⟨min (c / 2) r, lt_min hc2 hr, ?_⟩
  intro d hd hdist
  have hdclose : |d - c| < c / 2 := hdist.trans_le (min_le_left _ _)
  have hdpos : 0 < d := by
    have := (abs_lt.mp hdclose).1
    linarith
  exact hgap d ((mem_spectrum_posPart_iff hB hdpos).mpr hd)
    (hdist.trans_le (min_le_right _ _))

/-- Every positive spectral value is discrete when the positive part is compact. -/
theorem isDiscreteSpectralValue_of_pos
    {B : Op} (hB : IsSelfAdjoint B) (hcompact : IsCompactOperator (B⁺ : Op))
    {c : ℝ} (hc : 0 < c) (hmem : c ∈ spectrum ℝ B) :
    IsDiscreteSpectralValue B c :=
  ⟨⟨hmem, isolation_radius_of_compact_posPart hB hcompact hc hmem⟩,
    hasEigenvalue_of_mem_spectrum_of_compact_posPart hB hcompact hc hmem,
    finiteDimensional_eigenspace_of_compact_posPart hB hcompact hc⟩

/-- The spectral supremum is positive and discrete under the abstract
compact-positive-part and positive-witness hypotheses. -/
theorem spectralSupremum_pos_and_discrete
    {B : Op} (hB : IsSelfAdjoint B) (hcompact : IsCompactOperator (B⁺ : Op))
    {v : H} (hv : 0 < (inner ℂ v (B v)).re) :
    0 < sSup (spectrum ℝ B) ∧ IsDiscreteSpectralValue B (sSup (spectrum ℝ B)) := by
  obtain ⟨c, hc, hgreatest, -⟩ :=
    exists_positive_greatest_spectral_eigenvalue hB hcompact hv
  rw [hgreatest.csSup_eq]
  exact ⟨hc, isDiscreteSpectralValue_of_pos hB hcompact hc hgreatest.1⟩

/-- No point of a nondegenerate interval contained in a set is isolated in
that set. This includes both endpoints. -/
theorem no_isolation_radius_of_Icc_subset
    {s : Set ℝ} {a b c : ℝ} (hab : a < b) (hc : c ∈ Icc a b)
    (hsub : Icc a b ⊆ s) :
    ¬ ∃ r : ℝ, 0 < r ∧ ∀ d ∈ s, |d - c| < r → d = c := by
  rintro ⟨r, hr, hiso⟩
  by_cases hcb : c < b
  · let δ := min (r / 2) ((b - c) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
    have hδb : δ ≤ (b - c) / 2 := min_le_right _ _
    have hdc : c + δ ∈ Icc a b := ⟨by linarith [hc.1], by linarith⟩
    have hdist : |(c + δ) - c| < r := by
      simpa only [add_sub_cancel_left, abs_of_pos hδ] using hδr
    have := hiso (c + δ) (hsub hdc) hdist
    linarith
  · have hcb' : c = b := le_antisymm hc.2 (le_of_not_gt hcb)
    let δ := min (r / 2) ((c - a) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
    have hδa : δ ≤ (c - a) / 2 := min_le_right _ _
    have hdc : c - δ ∈ Icc a b := ⟨by linarith, by linarith [hc.2]⟩
    have hdist : |(c - δ) - c| < r := by
      have heq : c - δ - c = -δ := by ring
      rw [heq, abs_neg, abs_of_pos hδ]
      exact hδr
    have := hiso (c - δ) (hsub hdc) hdist
    linarith

omit [CompleteSpace H] in
/-- An interval in the ordinary spectrum lies in the essential spectrum,
without a weak-convergence argument or Weyl's criterion. -/
theorem Icc_subset_essentialSpectrum_of_subset_spectrum
    {B : Op} {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ spectrum ℝ B) :
    Icc a b ⊆ essentialSpectrum B := by
  intro c hc
  refine ⟨hsub hc, ?_⟩
  intro hdiscrete
  exact no_isolation_radius_of_Icc_subset hab hc hsub hdiscrete.1.2

/-- The paper's essential-spectrum conclusion from the three abstract
inputs actually needed: a lower bound, a compact positive part, and the
ordinary spectral inclusion of the interval. -/
theorem essentialSpectrum_eq_Icc
    {B : Op} (hB : IsSelfAdjoint B) (hcompact : IsCompactOperator (B⁺ : Op))
    (hlower : (-1 : ℝ) • (1 : Op) ≤ B)
    (hinterval : Icc (-1 : ℝ) 0 ⊆ spectrum ℝ B) :
    essentialSpectrum B = Icc (-1 : ℝ) 0 := by
  apply Set.Subset.antisymm
  · intro c hc
    have hlower' : algebraMap ℝ Op (-1) ≤ B := by
      simpa only [Algebra.algebraMap_eq_smul_one] using hlower
    have hc_lower : -1 ≤ c :=
      (algebraMap_le_iff_le_spectrum hB).mp hlower' c hc.1
    refine ⟨hc_lower, ?_⟩
    by_contra hcpos
    exact hc.2 (isDiscreteSpectralValue_of_pos hB hcompact (lt_of_not_ge hcpos) hc.1)
  · exact Icc_subset_essentialSpectrum_of_subset_spectrum (by norm_num) hinterval

end BrackenMelloy.Spectral
