module

public import BrackenMelloy.Operator.CanonicalEigenfunction
public import BrackenMelloy.Operator.PositiveWitness
public import BrackenMelloy.Spectral.Essential

/-! # The spectral maximum and the Rayleigh maximizers -/

@[expose] public section

noncomputable section

open Complex Set MeasureTheory

namespace BrackenMelloy

/-- The real spectral supremum is an upper bound on every quadratic form
of a bounded selfadjoint operator. -/
theorem reApplyInnerSelf_le_spectralSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {B : E →L[ℂ] E}
    (hB : IsSelfAdjoint B) (f : E) :
    B.reApplyInnerSelf f ≤ sSup (spectrum ℝ B) * ‖f‖ ^ 2 := by
  have hbound : B ≤ algebraMap ℝ (E →L[ℂ] E) (sSup (spectrum ℝ B)) := by
    apply (le_algebraMap_iff_spectrum_le hB).mpr
    intro x hx
    exact le_csSup (spectrum.isCompact ℝ B).bddAbove hx
  have hpos := (ContinuousLinearMap.le_def.mp hbound).re_inner_nonneg_left f
  change 0 ≤ (inner ℂ (((sSup (spectrum ℝ B) : ℝ) : ℂ) • f - B f) f).re at hpos
  simp only [inner_sub_left, inner_smul_left, conj_ofReal, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow, ← ofReal_mul, sub_re, ofReal_re] at hpos
  exact sub_nonneg.mp hpos

theorem unit_reApplyInnerSelf_le_spectralSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {B : E →L[ℂ] E}
    (hB : IsSelfAdjoint B) {f : E} (hf : ‖f‖ = 1) :
    B.reApplyInnerSelf f ≤ sSup (spectrum ℝ B) := by
  simpa only [hf, one_pow, mul_one] using reApplyInnerSelf_le_spectralSup hB f

theorem reApplyInnerSelf_of_unit_eigenvector {B : H →L[ℂ] H} {c : ℝ} {f : H}
    (hf : B f = (c : ℂ) • f) (hnorm : ‖f‖ = 1) : B.reApplyInnerSelf f = c := by
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, hf, inner_smul_left, conj_ofReal,
    inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_eq_complex_ofReal,
    ofReal_one, one_pow, mul_one]
  rfl

/-- At the spectral maximum, every unit maximizer is one phase multiple
of the canonical eigenvector. -/
theorem IsKernelOperator.spectral_maximizer_eq_phase
    {B : H →L[ℂ] H} (hK : IsKernelOperator B) (hSA : IsSelfAdjoint B)
    (hc : 0 < sSup (spectrum ℝ B)) {f v : H}
    (hf : IsCanonicalEigenfunction B ((sSup (spectrum ℝ B) : ℝ) : ℂ) f)
    (hvnorm : ‖v‖ = 1) (hvmax : B.reApplyInnerSelf v = sSup (spectrum ℝ B)) :
    ∃ θ : ℝ, v = exp ((θ : ℂ) * I) • f :=
  hK.unit_maximizer_eq_phase hSA hc.ne' hf.1 hf.2.1
    (fun _ hw => unit_reApplyInnerSelf_le_spectralSup hSA hw) hvnorm hvmax

/-- The unit maximizers are exactly the phase orbit of the canonical
eigenvector at the spectral supremum. -/
theorem IsKernelOperator.spectral_maximizer_iff_phase
    {B : H →L[ℂ] H} (hK : IsKernelOperator B) (hSA : IsSelfAdjoint B)
    (hc : 0 < sSup (spectrum ℝ B)) {f v : H}
    (hf : IsCanonicalEigenfunction B ((sSup (spectrum ℝ B) : ℝ) : ℂ) f) :
    (‖v‖ = 1 ∧ B.reApplyInnerSelf v = sSup (spectrum ℝ B)) ↔
      ∃ θ : ℝ, v = exp ((θ : ℂ) * I) • f := by
  constructor
  · rintro ⟨hvnorm, hvmax⟩
    exact hK.spectral_maximizer_eq_phase hSA hc hf hvnorm hvmax
  · rintro ⟨θ, rfl⟩
    have hnorm : ‖exp ((θ : ℂ) * I) • f‖ = 1 := by
      rw [norm_smul, norm_exp_ofReal_mul_I, hf.2.1, one_mul]
    refine ⟨hnorm, reApplyInnerSelf_of_unit_eigenvector ?_ hnorm⟩
    rw [map_smul, hf.1, smul_smul, smul_smul]
    congr 1
    ring

end BrackenMelloy
