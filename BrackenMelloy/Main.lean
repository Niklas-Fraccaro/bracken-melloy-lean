module

public import BrackenMelloy.Operator.ExtensionUniqueness
public import BrackenMelloy.Operator.Rayleigh
public import BrackenMelloy.Spectral.Backflow

/-!
# The three main results of the Bracken–Melloy paper

The operator in these statements is the explicit Fourier-defined operator
`backflowOperator`. Its agreement with the original sine kernel, including
uniqueness of the bounded extension from `C_c^∞(0,∞)`, has been proved.
No analytic estimate or kernel realization is an assumption of these results.

Evaluation at zero always means evaluation of the unique entire
representative, never evaluation of an arbitrary representative of an `Lp` class.
-/

@[expose] public section

noncomputable section

open Complex Set

namespace BrackenMelloy

/-- Theorem 1.1: unique bounded selfadjoint extension, operator bounds,
essential spectrum, compact positive part, and a positive discrete maximum. -/
theorem theorem_1_1 :
    (∃! C : H →L[ℂ] H, HasOriginalSineKernel C ∧ IsSelfAdjoint C) ∧
    (-1 : H →L[ℂ] H) ≤ backflowOperator ∧
    backflowOperator ≤ (1 : H →L[ℂ] H) ∧
    Spectral.essentialSpectrum backflowOperator = Icc (-1 : ℝ) 0 ∧
    IsCompactOperator (backflowOperator⁺ : H →L[ℂ] H) ∧
    0 < brackenMelloyConstant ∧
    Spectral.IsDiscreteSpectralValue backflowOperator brackenMelloyConstant := by
  refine ⟨?_, neg_one_le_backflowOperator, backflowOperator_le_one,
    essentialSpectrum_backflowOperator, isCompactOperator_backflowOperator_posPart,
    brackenMelloyConstant_pos, brackenMelloyConstant_discrete⟩
  exact ⟨backflowOperator,
    ⟨backflowOperator_hasOriginalSineKernel, backflowOperator_isSelfAdjoint⟩,
    fun C hC => eq_backflowOperator_of_positiveTest_sine C hC.1⟩

/-- The unique entire representative of each nonzero-eigenvalue eigenfunction. -/
theorem backflow_eigenfunction_entire {c : ℂ} (hc : c ≠ 0) {f : H}
    (hf : backflowOperator f = c • f) :
    ∃! F : ℂ → ℂ, IsEntireRepresentative f F :=
  backflowOperator_isKernelOperator.existsUnique_entire_eigenfunction hc hf

/-- Nonvanishing at the origin, in fact for every nonzero eigenvalue. -/
theorem backflow_eigenfunction_origin_ne_zero {c : ℂ} (hc : c ≠ 0) {f : H}
    (hf : backflowOperator f = c • f) (hf0 : f ≠ 0) :
    eigenfunctionRepresentative c f 0 ≠ 0 :=
  backflowOperator_isKernelOperator.eigenfunction_origin_ne_zero hc hf hf0

/-- Every nonzero eigenvalue of the actual operator is simple. -/
theorem backflow_eigenvalue_simple {c : ℂ} (hc : c ≠ 0)
    (hEigen : Module.End.HasEigenvalue backflowOperator.toLinearMap c) :
    Module.finrank ℂ (Module.End.eigenspace backflowOperator.toLinearMap c) = 1 :=
  backflowOperator_isKernelOperator.finrank_eigenspace_eq_one hc hEigen

/-- Theorem 1.2, with the positive-eigenvalue hypotheses stated as in the paper. -/
theorem theorem_1_2 :
    (∀ (c : ℂ) (f : H), c ≠ 0 → backflowOperator f = c • f →
      ∃! F : ℂ → ℂ, IsEntireRepresentative f F) ∧
    (∀ (c : ℝ) (f : H), 0 < c → backflowOperator f = (c : ℂ) • f → f ≠ 0 →
      eigenfunctionRepresentative (c : ℂ) f 0 ≠ 0 ∧
      Module.finrank ℂ (Module.End.eigenspace backflowOperator.toLinearMap (c : ℂ)) = 1) := by
  refine ⟨fun _c _f hc hf => backflow_eigenfunction_entire hc hf, ?_⟩
  intro c f hc hf hf0
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  refine ⟨backflow_eigenfunction_origin_ne_zero hc0 hf hf0,
    backflow_eigenvalue_simple hc0 ?_⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hf, hf0⟩

/-- Exactly one unit top eigenfunction has positive real value at zero. -/
theorem existsUnique_maximalEigenfunction :
    ∃! f : H, IsCanonicalEigenfunction backflowOperator (brackenMelloyConstant : ℂ) f :=
  backflowOperator_isKernelOperator.existsUnique_canonicalEigenfunction
    (ofReal_ne_zero.mpr brackenMelloyConstant_pos.ne') brackenMelloyConstant_hasEigenvalue

/-- The uniquely phase-normalized maximizing eigenfunction. -/
def maximalEigenfunction : H := Classical.choose existsUnique_maximalEigenfunction

theorem maximalEigenfunction_spec :
    IsCanonicalEigenfunction backflowOperator (brackenMelloyConstant : ℂ)
      maximalEigenfunction :=
  (Classical.choose_spec existsUnique_maximalEigenfunction).1

theorem maximalEigenfunction_entire :
    IsEntireRepresentative maximalEigenfunction
      (eigenfunctionRepresentative (brackenMelloyConstant : ℂ) maximalEigenfunction) :=
  backflowOperator_isKernelOperator.entire_eigenfunction
    (ofReal_ne_zero.mpr brackenMelloyConstant_pos.ne') maximalEigenfunction_spec.1

theorem maximalEigenfunction_origin_positive :
    ∃ r : ℝ, 0 < r ∧
      eigenfunctionRepresentative (brackenMelloyConstant : ℂ) maximalEigenfunction 0 = (r : ℂ) := by
  simpa only [eigenfunctionEvaluation_apply] using maximalEigenfunction_spec.2.2

/-- The entire representative of the normalized maximizer is real on the real axis. -/
theorem maximalEigenfunction_real (p : ℝ) :
    (eigenfunctionRepresentative (brackenMelloyConstant : ℂ)
      maximalEigenfunction (p : ℂ)).im = 0 :=
  backflowOperator_isKernelOperator.canonicalEigenfunction_real
    brackenMelloyConstant_pos.ne' maximalEigenfunction_spec p

/-- The maximum Rayleigh value is attained, and its unit maximizers are
exactly the complex phase multiples of the canonical eigenfunction. -/
theorem unit_maximizers_iff_phase (v : H) :
    (‖v‖ = 1 ∧ (inner ℂ v (backflowOperator v)).re = brackenMelloyConstant) ↔
      ∃ θ : ℝ, v = exp ((θ : ℂ) * I) • maximalEigenfunction := by
  have hinner : (inner ℂ v (backflowOperator v)).re =
      backflowOperator.reApplyInnerSelf v := inner_re_symm (𝕜 := ℂ) _ _
  rw [hinner]
  exact backflowOperator_isKernelOperator.spectral_maximizer_iff_phase
    backflowOperator_isSelfAdjoint brackenMelloyConstant_pos maximalEigenfunction_spec

/-- The spectral supremum is an upper bound for the quadratic form on the unit sphere. -/
theorem unit_quadraticForm_le_brackenMelloyConstant {v : H} (hv : ‖v‖ = 1) :
    (inner ℂ v (backflowOperator v)).re ≤ brackenMelloyConstant := by
  have hinner : (inner ℂ v (backflowOperator v)).re =
      backflowOperator.reApplyInnerSelf v := inner_re_symm (𝕜 := ℂ) _ _
  rw [hinner]
  exact unit_reApplyInnerSelf_le_spectralSup backflowOperator_isSelfAdjoint hv

/-- Corollary 1.3: uniqueness, realness and the full set of unit maximizers. -/
theorem corollary_1_3 :
    ∃! f : H,
      IsCanonicalEigenfunction backflowOperator (brackenMelloyConstant : ℂ) f ∧
      (∀ p : ℝ, (eigenfunctionRepresentative (brackenMelloyConstant : ℂ) f (p : ℂ)).im = 0) ∧
      (∀ v : H,
        (‖v‖ = 1 ∧ (inner ℂ v (backflowOperator v)).re = brackenMelloyConstant) ↔
          ∃ θ : ℝ, v = exp ((θ : ℂ) * I) • f) := by
  refine ⟨maximalEigenfunction,
    ⟨maximalEigenfunction_spec, maximalEigenfunction_real, unit_maximizers_iff_phase⟩, ?_⟩
  intro f hf
  exact backflowOperator_isKernelOperator.canonicalEigenfunction_unique
    (ofReal_ne_zero.mpr brackenMelloyConstant_pos.ne') hf.1 maximalEigenfunction_spec

end BrackenMelloy
