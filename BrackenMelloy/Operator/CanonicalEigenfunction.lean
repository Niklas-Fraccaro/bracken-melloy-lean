module

public import BrackenMelloy.Operator.Simplicity
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Canonical normalization and uniqueness of maximizers

A simple eigenspace with nonzero evaluation at the origin has a unique unit
vector whose value there is positive real.  The real kernel makes this vector
invariant under complex conjugation.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Metric
open scoped ComplexConjugate

namespace BrackenMelloy

/-- Unit norm and positive real value at the origin fix the phase. -/
def IsCanonicalEigenfunction (B : H →L[ℂ] H) (c : ℂ) (f : H) : Prop :=
  B f = c • f ∧ ‖f‖ = 1 ∧
    ∃ r : ℝ, 0 < r ∧ eigenfunctionEvaluation c 0 f = (r : ℂ)

theorem IsKernelOperator.exists_canonicalEigenfunction {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0)
    (hEigen : Module.End.HasEigenvalue B.toLinearMap c) :
    ∃ f : H, IsCanonicalEigenfunction B c f := by
  obtain ⟨v, hv, hv0⟩ := hEigen.exists_hasEigenvector
  have hvEig : B v = c • v := Module.End.mem_eigenspace_iff.mp hv
  let e := eigenfunctionEvaluation c 0 v
  have he : e ≠ 0 := hB.eigenfunctionEvaluation_ne_zero hc hvEig hv0
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he
  let a : ℂ := (‖e‖ : ℂ) / (e * (‖v‖ : ℂ))
  refine ⟨a • v, ?_, ?_, ‖e‖ / ‖v‖, div_pos hepos hn, ?_⟩
  · rw [map_smul, hvEig, smul_smul, smul_smul]
    congr 1
    ring
  · rw [norm_smul]
    dsimp [a]
    rw [norm_div, norm_mul, norm_real, norm_norm, norm_real, norm_norm]
    field_simp
  · rw [map_smul, smul_eq_mul]
    change (↑‖e‖ / (e * ↑‖v‖)) * e = ↑(‖e‖ / ‖v‖)
    rw [ofReal_div]
    field_simp

theorem IsKernelOperator.canonicalEigenfunction_unique {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) {f g : H}
    (hf : IsCanonicalEigenfunction B c f) (hg : IsCanonicalEigenfunction B c g) : f = g := by
  obtain ⟨hfEig, hfnorm, r, hr, hfr⟩ := hf
  obtain ⟨hgEig, hgnorm, s, hs, hgs⟩ := hg
  have hg0 : g ≠ 0 := by intro h; simp [h] at hgnorm
  have heq := hB.eigenvectors_proportional hc hfEig hgEig hg0
  rw [hfr, hgs] at heq
  have hnorm := congrArg norm heq
  rw [hfnorm, norm_smul, hgnorm, mul_one, norm_div,
    Complex.norm_of_nonneg hr.le, Complex.norm_of_nonneg hs.le] at hnorm
  have hratio : (r : ℂ) / (s : ℂ) = 1 := by
    exact_mod_cast hnorm.symm
  simpa only [hratio, one_smul] using heq

theorem IsKernelOperator.existsUnique_canonicalEigenfunction {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0)
    (hEigen : Module.End.HasEigenvalue B.toLinearMap c) :
    ∃! f : H, IsCanonicalEigenfunction B c f := by
  obtain ⟨f, hf⟩ := hB.exists_canonicalEigenfunction hc hEigen
  exact ⟨f, hf, fun g hg => hB.canonicalEigenfunction_unique hc hg hf⟩

lemma entireKernelIntegral_star_ofReal (f : H) (p : ℝ) :
    entireKernelIntegral (star f) (p : ℂ) = conj (entireKernelIntegral f (p : ℂ)) := by
  unfold entireKernelIntegral
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star f] with q hq
  simp only [hq, Pi.star_apply, kernelComplex_ofReal, map_mul, conj_ofReal,
    ← RCLike.star_def]

theorem IsKernelOperator.map_star {B : H →L[ℂ] H} (hB : IsKernelOperator B) (f : H) :
    B (star f) = star (B f) := by
  apply Lp.ext
  filter_upwards [hB (star f), hB f, Lp.coeFn_star (B f)] with p hp hpf hstar
  rw [hp, hstar, Pi.star_apply, hpf]
  exact entireKernelIntegral_star_ofReal f p

theorem eigenfunctionRepresentative_star_ofReal (c p : ℝ) (f : H) :
    eigenfunctionRepresentative (c : ℂ) (star f) (p : ℂ) =
      conj (eigenfunctionRepresentative (c : ℂ) f (p : ℂ)) := by
  simp [eigenfunctionRepresentative, entireKernelIntegral_star_ofReal]

theorem eigenfunctionEvaluation_star_at_zero (c : ℝ) (f : H) :
    eigenfunctionEvaluation (c : ℂ) 0 (star f) =
      conj (eigenfunctionEvaluation (c : ℂ) 0 f) := by
  rw [eigenfunctionEvaluation_apply, eigenfunctionEvaluation_apply]
  exact eigenfunctionRepresentative_star_ofReal c 0 f

lemma norm_star_halfLine (f : H) : ‖star f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star f), eLpNorm_star]

lemma star_ofReal_smul_halfLine (c : ℝ) (f : H) :
    star ((c : ℂ) • f) = (c : ℂ) • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star ((c : ℂ) • f), Lp.coeFn_smul (c : ℂ) f,
    Lp.coeFn_smul (c : ℂ) (star f), Lp.coeFn_star f] with q h₁ h₂ h₃ h₄
  simp only [h₁, h₃, Pi.star_apply, h₂, h₄, Pi.smul_apply, smul_eq_mul,
    star_mul, Complex.star_def, conj_ofReal, mul_comm]

/-- The unique canonical eigenvector is real as an `L²` class. -/
theorem IsKernelOperator.star_canonicalEigenfunction {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℝ} (hc : c ≠ 0) {f : H}
    (hf : IsCanonicalEigenfunction B (c : ℂ) f) : star f = f := by
  have hconj : IsCanonicalEigenfunction B (c : ℂ) (star f) := by
    obtain ⟨hfEig, hfnorm, r, hr, hfr⟩ := hf
    refine ⟨?_, by simpa only [norm_star_halfLine] using hfnorm, r, hr, ?_⟩
    · rw [hB.map_star, hfEig, star_ofReal_smul_halfLine]
    · rw [eigenfunctionEvaluation_star_at_zero, hfr, conj_ofReal]
  exact hB.canonicalEigenfunction_unique (by exact_mod_cast hc) hconj hf

/-- The entire representative of the canonical eigenvector is real on the
whole real axis. -/
theorem IsKernelOperator.canonicalEigenfunction_real {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℝ} (hc : c ≠ 0) {f : H}
    (hf : IsCanonicalEigenfunction B (c : ℂ) f) (p : ℝ) :
    (eigenfunctionRepresentative (c : ℂ) f (p : ℂ)).im = 0 := by
  have h := eigenfunctionRepresentative_star_ofReal c p f
  rw [hB.star_canonicalEigenfunction hc hf] at h
  have him := congrArg Complex.im h
  simp only [conj_im] at him
  linarith

/-- Unit vectors in a nonzero eigenspace differ by a phase. -/
theorem IsKernelOperator.unit_eigenvectors_eq_phase {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) {f g : H}
    (hf : B f = c • f) (hg : B g = c • g) (hfnorm : ‖f‖ = 1) (hgnorm : ‖g‖ = 1) :
    ∃ θ : ℝ, f = exp ((θ : ℂ) * I) • g := by
  have hg0 : g ≠ 0 := by intro h; simp [h] at hgnorm
  let a := eigenfunctionEvaluation c 0 f / eigenfunctionEvaluation c 0 g
  have heq : f = a • g := hB.eigenvectors_proportional hc hf hg hg0
  have hnorm : ‖a‖ = 1 := by
    have := congrArg norm heq
    simpa only [hfnorm, norm_smul, hgnorm, mul_one] using this.symm
  refine ⟨arg a, ?_⟩
  have hphase : exp ((arg a : ℂ) * I) = a := by
    simpa only [hnorm, ofReal_one, one_mul] using norm_mul_exp_arg_mul_I a
  simpa only [hphase] using heq

/-- Every unit vector attaining the upper Rayleigh bound differs from a
unit top eigenvector by one complex phase. -/
theorem IsKernelOperator.unit_maximizer_eq_phase {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) (hSA : IsSelfAdjoint B)
    {c : ℝ} (hc : c ≠ 0) {f v : H}
    (hf : B f = (c : ℂ) • f) (hfnorm : ‖f‖ = 1)
    (hupper : ∀ w : H, ‖w‖ = 1 → B.reApplyInnerSelf w ≤ c)
    (hvnorm : ‖v‖ = 1) (hvmax : B.reApplyInnerSelf v = c) :
    ∃ θ : ℝ, v = exp ((θ : ℂ) * I) • f := by
  have hmax : IsMaxOn B.reApplyInnerSelf (sphere (0 : H) ‖v‖) v := by
    intro w hw
    rw [hvmax]
    apply hupper w
    simpa only [mem_sphere, dist_zero_right, hvnorm] using hw
  have hv := hSA.eq_smul_self_of_isLocalExtrOn (Or.inr hmax.isLocalMaxOn)
  have hray : B.rayleighQuotient v = c := by
    simp only [ContinuousLinearMap.rayleighQuotient, hvmax, hvnorm, one_pow, div_one]
  rw [hray] at hv
  exact hB.unit_eigenvectors_eq_phase (c := (c : ℂ))
    (ofReal_ne_zero.mpr hc) hv hf hvnorm hfnorm

end BrackenMelloy
