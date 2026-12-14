module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-!
# Compact positive parts and positive eigenvalues

This file provides the abstract, quotient-free spectral arguments used in the
Bracken–Melloy project. The analytic input is supplied separately: a compact
difference between an operator and tail compressions, an asymptotically
nonpositive upper bound on the latter, and a positive quadratic-form witness.
-/

@[expose] public section

noncomputable section

open Filter Module
open scoped Topology InnerProductSpace

namespace BrackenMelloy.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

local notation "Op" => H →L[ℂ] H

/-- Compactness is preserved by taking the difference of the two continuous
functional calculi on a common compact spectral set. -/
theorem isCompactOperator_cfcHomSuperset_sub
    {S T : Op} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hST : IsCompactOperator (S - T))
    {s : Set ℝ} [CompactSpace s]
    (hSs : spectrum ℝ S ⊆ s) (hTs : spectrum ℝ T ⊆ s)
    (f : C(s, ℝ)) :
    IsCompactOperator (cfcHomSuperset hS hSs f - cfcHomSuperset hT hTs f) := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    have hr : ContinuousMap.const s r = algebraMap ℝ C(s, ℝ) r := rfl
    simp only [hr, AlgHomClass.commutes, sub_self]
    exact isCompactOperator_zero
  | id =>
    simpa only [cfcHomSuperset_id] using hST
  | star_id =>
    simpa only [map_star, cfcHomSuperset_id, hS.star_eq, hT.star_eq] using hST
  | add f g hf hg =>
    simp only [map_add]
    rw [show cfcHomSuperset hS hSs f + cfcHomSuperset hS hSs g -
        (cfcHomSuperset hT hTs f + cfcHomSuperset hT hTs g) =
        (cfcHomSuperset hS hSs f - cfcHomSuperset hT hTs f) +
        (cfcHomSuperset hS hSs g - cfcHomSuperset hT hTs g) by abel]
    exact hf.add hg
  | mul f g hf hg =>
    simp only [map_mul]
    have h₁ := hf.comp_clm (cfcHomSuperset hS hSs g)
    have h₂ := hg.clm_comp (cfcHomSuperset hT hTs f)
    change IsCompactOperator
      ((cfcHomSuperset hS hSs f - cfcHomSuperset hT hTs f) *
        cfcHomSuperset hS hSs g) at h₁
    change IsCompactOperator
      (cfcHomSuperset hT hTs f *
        (cfcHomSuperset hS hSs g - cfcHomSuperset hT hTs g)) at h₂
    rw [show cfcHomSuperset hS hSs f * cfcHomSuperset hS hSs g -
        cfcHomSuperset hT hTs f * cfcHomSuperset hT hTs g =
        (cfcHomSuperset hS hSs f - cfcHomSuperset hT hTs f) *
          cfcHomSuperset hS hSs g +
        cfcHomSuperset hT hTs f *
          (cfcHomSuperset hS hSs g - cfcHomSuperset hT hTs g) by noncomm_ring]
    exact h₁.add h₂
  | frequently f hf =>
    exact isClosed_setOfPred_isCompactOperator.mem_of_frequently_of_tendsto hf
      (((cfcHomSuperset_continuous hS hSs).sub
        (cfcHomSuperset_continuous hT hTs)).tendsto f)

/-- Continuous functional calculus preserves compact differences of
selfadjoint operators. This uses polynomial density, not a Calkin algebra. -/
theorem isCompactOperator_cfc_sub
    {S T : Op} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hST : IsCompactOperator (S - T))
    (f : ℝ → ℝ) (hf : Continuous f) :
    IsCompactOperator (cfc f S - cfc f T) := by
  let s : Set ℝ := spectrum ℝ S ∪ spectrum ℝ T
  have hs : IsCompact s := (spectrum.isCompact ℝ S).union (spectrum.isCompact ℝ T)
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hSs : spectrum ℝ S ⊆ s := Set.subset_union_left
  have hTs : spectrum ℝ T ⊆ s := Set.subset_union_right
  have h := isCompactOperator_cfcHomSuperset_sub hS hT hST hSs hTs
    (⟨fun x : s ↦ f x, hf.comp continuous_subtypeVal⟩ : C(s, ℝ))
  rw [cfc_apply f S hS hf.continuousOn, cfc_apply f T hT hf.continuousOn]
  exact h

/-- In particular, taking positive parts preserves a compact difference. -/
theorem isCompactOperator_posPart_sub
    {S T : Op} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hST : IsCompactOperator (S - T)) :
    IsCompactOperator (S⁺ - T⁺) := by
  rw [CFC.posPart_def, CFC.posPart_def, cfcₙ_eq_cfc, cfcₙ_eq_cfc]
  exact isCompactOperator_cfc_sub hS hT hST (fun x : ℝ ↦ x⁺) (by fun_prop)

/-- An upper scalar bound controls the norm of the positive part. -/
theorem norm_posPart_le_of_le_scalar
    {T : Op} {ε : ℝ} (hε : 0 ≤ ε) (hT : T ≤ ε • (1 : Op)) :
    ‖T⁺‖ ≤ ε := by
  calc
    ‖T⁺‖ ≤ ‖(ε • (1 : Op))⁺‖ := CStarAlgebra.norm_posPart_mono hT
    _ = ‖ε • (1 : Op)‖ := by
      rw [CFC.posPart_smul_of_nonneg hε, CFC.posPart_one]
    _ = ε * ‖(1 : Op)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    _ ≤ ε := mul_le_of_le_one_right hε ContinuousLinearMap.norm_id_le

/-- If the operator differs compactly from selfadjoint operators whose
positive upper bounds tend to zero, its positive part is compact. -/
theorem isCompactOperator_posPart_of_tail_approximation
    {B : Op} (hB : IsSelfAdjoint B)
    (T : ℕ → Op) (hT : ∀ n, IsSelfAdjoint (T n))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hcompact : ∀ n, IsCompactOperator (B - T n))
    (hbound : ∀ n, T n ≤ ε n • (1 : Op)) :
    IsCompactOperator (B⁺ : Op) := by
  have hzero : Tendsto (fun n ↦ (T n)⁺) atTop (𝓝 (0 : Op)) :=
    squeeze_zero_norm (fun n ↦ norm_posPart_le_of_le_scalar (hε n) (hbound n)) hεlim
  apply isCompactOperator_of_tendsto
    (F := fun n ↦ B⁺ - (T n)⁺)
    (by simpa using tendsto_const_nhds.sub hzero)
  exact Filter.Eventually.of_forall fun n ↦
    isCompactOperator_posPart_sub hB (hT n) (hcompact n)

/-- The positive part satisfies the algebraic relation `B B⁺ = (B⁺)²`. -/
theorem mul_posPart_eq_posPart_mul_posPart
    {B : Op} (hB : IsSelfAdjoint B) :
    B * B⁺ = B⁺ * B⁺ := by
  calc
    B * B⁺ = (B⁺ - B⁻) * B⁺ := by rw [CFC.posPart_sub_negPart B hB]
    _ = B⁺ * B⁺ := by rw [sub_mul, CFC.negPart_mul_posPart, sub_zero]

/-- Multiplication by the negative part kills the positive part. -/
theorem negPart_mul_eq_neg_negPart_mul_negPart
    {B : Op} (hB : IsSelfAdjoint B) :
    B⁻ * B = -(B⁻ * B⁻) := by
  calc
    B⁻ * B = B⁻ * (B⁺ - B⁻) := by rw [CFC.posPart_sub_negPart B hB]
    _ = -(B⁻ * B⁻) := by rw [mul_sub, CFC.negPart_mul_posPart, zero_sub]

/-- Positive eigenvector equations for an operator and its positive part are
equivalent. The proof uses only positivity and the two algebraic relations. -/
theorem posPart_apply_eq_smul_iff
    {B : Op} (hB : IsSelfAdjoint B) {c : ℝ} (hc : 0 < c) (v : H) :
    B⁺ v = (c : ℂ) • v ↔ B v = (c : ℂ) • v := by
  constructor
  · intro hv
    have h := congrArg (fun T : Op ↦ T v) (mul_posPart_eq_posPart_mul_posPart hB)
    change B (B⁺ v) = B⁺ (B⁺ v) at h
    rw [hv, map_smul, map_smul, hv] at h
    exact smul_right_injective H (Complex.ofReal_ne_zero.mpr hc.ne') h
  · intro hv
    have h := congrArg (fun T : Op ↦ T v) (negPart_mul_eq_neg_negPart_mul_negPart hB)
    change B⁻ (B v) = -(B⁻ (B⁻ v)) at h
    rw [hv, map_smul] at h
    have hneg : B⁻ (B⁻ v) = ((-c : ℝ) : ℂ) • (B⁻ v) := by
      simpa only [Complex.ofReal_neg, neg_smul] using (neg_eq_iff_eq_neg.mpr h).symm
    have hzero : B⁻ v = 0 := by
      by_contra hn
      have heig : Module.End.HasEigenvalue (B⁻).toLinearMap ((-c : ℝ) : ℂ) :=
        Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr hneg, hn⟩
      have hnonneg : 0 ≤ -c := eigenvalue_nonneg_of_nonneg heig
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg B)).re_inner_nonneg_right
      linarith
    have hrepr := congrArg (fun T : Op ↦ T v) (CFC.posPart_sub_negPart B hB)
    change B⁺ v - B⁻ v = B v at hrepr
    simpa only [hzero, sub_zero] using hrepr.trans hv

/-- Equality of the positive eigenspaces, as actual submodules. -/
theorem eigenspace_eq_posPart
    {B : Op} (hB : IsSelfAdjoint B) {c : ℝ} (hc : 0 < c) :
    Module.End.eigenspace B.toLinearMap (c : ℂ) =
      Module.End.eigenspace (B⁺).toLinearMap (c : ℂ) := by
  ext v
  simp only [Module.End.mem_eigenspace_iff]
  exact (posPart_apply_eq_smul_iff hB hc v).symm

/-- Positive eigenvalues are unchanged by taking the positive part. -/
theorem hasEigenvalue_posPart_iff
    {B : Op} (hB : IsSelfAdjoint B) {c : ℝ} (hc : 0 < c) :
    Module.End.HasEigenvalue (B⁺).toLinearMap (c : ℂ) ↔
      Module.End.HasEigenvalue B.toLinearMap (c : ℂ) := by
  simp only [Module.End.hasEigenvalue_iff, eigenspace_eq_posPart hB hc]

/-- Compactness of the positive part forces every positive eigenspace to be
finite-dimensional, even when the original operator is not compact. -/
theorem finiteDimensional_eigenspace_of_compact_posPart
    {B : Op} (hB : IsSelfAdjoint B) (hcompact : IsCompactOperator (B⁺ : Op))
    {c : ℝ} (hc : 0 < c) :
    FiniteDimensional ℂ (Module.End.eigenspace B.toLinearMap (c : ℂ)) := by
  rw [eigenspace_eq_posPart hB hc]
  exact ContinuousLinearMap.finite_dimensional_eigenspace hcompact
    (c : ℂ) (Complex.ofReal_ne_zero.mpr hc.ne')

/-- The positive real spectra of an operator and its positive part agree. -/
theorem mem_spectrum_posPart_iff
    {B : Op} (hB : IsSelfAdjoint B) {c : ℝ} (hc : 0 < c) :
    c ∈ spectrum ℝ B⁺ ↔ c ∈ spectrum ℝ B := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc, cfc_map_spectrum (fun x : ℝ ↦ x⁺) B hB]
  constructor
  · rintro ⟨x, hx, hxc⟩
    have hxpos : 0 < x := by
      by_contra hxpos
      have hxnonpos : x ≤ 0 := le_of_not_gt hxpos
      have : c = 0 := by simpa [posPart_def, max_eq_right hxnonpos] using hxc.symm
      linarith
    have hxc' : x = c := by simpa [posPart_def, max_eq_left hxpos.le] using hxc
    simpa only [hxc'] using hx
  · intro hmem
    exact ⟨c, hmem, by simp [posPart_def, max_eq_left hc.le]⟩

/-- Every positive spectral value is an eigenvalue when the positive part is
compact. -/
theorem hasEigenvalue_of_mem_spectrum_of_compact_posPart
    {B : Op} (hB : IsSelfAdjoint B) (hcompact : IsCompactOperator (B⁺ : Op))
    {c : ℝ} (hc : 0 < c) (hmem : c ∈ spectrum ℝ B) :
    Module.End.HasEigenvalue B.toLinearMap (c : ℂ) := by
  apply (hasEigenvalue_posPart_iff hB hc).mp
  apply (hcompact.hasEigenvalue_iff_mem_spectrum (Complex.ofReal_ne_zero.mpr hc.ne')).mpr
  exact spectrum.algebraMap_mem ℂ ((mem_spectrum_posPart_iff hB hc).mpr hmem)

/-- A positive quadratic-form witness makes the positive part nonzero. -/
theorem posPart_ne_zero_of_positive_inner
    {B : Op} (hB : IsSelfAdjoint B) {v : H}
    (hv : 0 < (inner ℂ v (B v)).re) : B⁺ ≠ 0 := by
  intro hzero
  have hnonpos : B ≤ 0 := (CFC.posPart_eq_zero_iff B hB).mp hzero
  have h := (ContinuousLinearMap.le_def.mp hnonpos).re_inner_nonneg_right v
  have hle : (inner ℂ v (B v)).re ≤ 0 := by
    simpa using h
  exact (not_lt_of_ge hle) hv

/-- Existence of a positive spectral maximum, with an eigenvector, from a
compact positive part and one positive quadratic-form witness. -/
theorem exists_positive_greatest_spectral_eigenvalue
    {B : Op} (hB : IsSelfAdjoint B) (hcompact : IsCompactOperator (B⁺ : Op))
    {v : H} (hv : 0 < (inner ℂ v (B v)).re) :
    ∃ c : ℝ, 0 < c ∧ IsGreatest (spectrum ℝ B) c ∧
      Module.End.HasEigenvalue B.toLinearMap (c : ℂ) := by
  have hvzero : v ≠ 0 := by
    intro hzero
    simp [hzero] at hv
  have : Nontrivial H := ⟨⟨v, 0, hvzero⟩⟩
  have hc : 0 < ‖B⁺‖ := norm_pos_iff.mpr (posPart_ne_zero_of_positive_inner hB hv)
  have hmem : ‖B⁺‖ ∈ spectrum ℝ B :=
    (mem_spectrum_posPart_iff hB hc).mp
      (CStarAlgebra.norm_mem_spectrum_of_nonneg B⁺ (CFC.posPart_nonneg B))
  have hbound : B ≤ algebraMap ℝ Op ‖B⁺‖ :=
    (CFC.le_posPart hB).trans (IsSelfAdjoint.le_algebraMap_norm_self B⁺)
  refine ⟨‖B⁺‖, hc, ⟨hmem, ?_⟩,
    hasEigenvalue_of_mem_spectrum_of_compact_posPart hB hcompact hc hmem⟩
  exact (le_algebraMap_iff_spectrum_le hB).mp hbound

end BrackenMelloy.Spectral
