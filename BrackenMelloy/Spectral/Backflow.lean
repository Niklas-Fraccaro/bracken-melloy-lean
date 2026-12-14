module

public import BrackenMelloy.Localization.HardTail
public import BrackenMelloy.Operator.KernelClosure
public import BrackenMelloy.Operator.SpectrumTransport
public import BrackenMelloy.Operator.PositiveWitness
public import BrackenMelloy.Operator.FunctionalCalculus
public import BrackenMelloy.Spectral.Essential

/-!
# Essential spectrum and the positive spectral maximum of the actual operator

All analytic inputs are proved for the explicit Fourier-defined operator and
the original Bracken–Melloy kernel. No operator model or tail estimate occurs
as an additional hypothesis in the statements below.
-/

@[expose] public section

noncomputable section

open Set Module

namespace BrackenMelloy

/-- The positive part of the actual Bracken–Melloy operator is compact. -/
theorem isCompactOperator_backflowOperator_posPart :
    IsCompactOperator (backflowOperator⁺ : H →L[ℂ] H) := by
  apply Spectral.isCompactOperator_posPart_of_tail_approximation
    backflowOperator_isSelfAdjoint
    (fun n ↦ tailCompression backflowOperator (tailRadius n))
    (fun n ↦ tailCompression_isSelfAdjoint backflowOperator_isSelfAdjoint (tailRadius n))
    tailEpsilonSeq tailEpsilonSeq_nonneg tendsto_tailEpsilonSeq
  · intro n
    exact isCompactOperator_sub_tailCompression backflowOperator_isKernelOperator
      (tailRadius n) (tailRadius_pos n).le
  · intro n
    exact tailCompression_backflowOperator_le (tailRadius n) (tailRadius_pos n)

/-- The essential spectrum in the paper's convention is exactly `[-1,0]`. -/
theorem essentialSpectrum_backflowOperator :
    Spectral.essentialSpectrum backflowOperator = Icc (-1 : ℝ) 0 := by
  apply Spectral.essentialSpectrum_eq_Icc backflowOperator_isSelfAdjoint
    isCompactOperator_backflowOperator_posPart
  · convert neg_one_le_backflowOperator using 1
    apply ContinuousLinearMap.ext
    intro f
    change (((-1 : ℝ) : ℂ) • f) = -f
    simp
  · exact interval_subset_spectrum_backflowOperator

/-- Every positive spectral value is an isolated eigenvalue of finite multiplicity. -/
theorem discrete_of_positive_backflow_spectrum {c : ℝ}
    (hc : 0 < c) (hmem : c ∈ spectrum ℝ backflowOperator) :
    Spectral.IsDiscreteSpectralValue backflowOperator c :=
  Spectral.isDiscreteSpectralValue_of_pos backflowOperator_isSelfAdjoint
    isCompactOperator_backflowOperator_posPart hc hmem

/-- The spectral supremum is strictly positive and belongs to the discrete spectrum. -/
theorem brackenMelloyConstant_pos_and_discrete :
    0 < brackenMelloyConstant ∧
      Spectral.IsDiscreteSpectralValue backflowOperator brackenMelloyConstant :=
  Spectral.spectralSupremum_pos_and_discrete backflowOperator_isSelfAdjoint
    isCompactOperator_backflowOperator_posPart
    backflowOperator_isKernelOperator.positiveTrialVector_pos

theorem brackenMelloyConstant_pos : 0 < brackenMelloyConstant :=
  brackenMelloyConstant_pos_and_discrete.1

theorem brackenMelloyConstant_discrete :
    Spectral.IsDiscreteSpectralValue backflowOperator brackenMelloyConstant :=
  brackenMelloyConstant_pos_and_discrete.2

theorem brackenMelloyConstant_mem_spectrum :
    brackenMelloyConstant ∈ spectrum ℝ backflowOperator :=
  brackenMelloyConstant_discrete.1.1

theorem brackenMelloyConstant_isGreatest :
    IsGreatest (spectrum ℝ backflowOperator) brackenMelloyConstant :=
  ⟨brackenMelloyConstant_mem_spectrum, fun _c hc ↦
    le_csSup (spectrum.isCompact ℝ backflowOperator).bddAbove hc⟩

theorem brackenMelloyConstant_hasEigenvalue :
    Module.End.HasEigenvalue backflowOperator.toLinearMap (brackenMelloyConstant : ℂ) :=
  brackenMelloyConstant_discrete.2.1

theorem brackenMelloyConstant_finiteDimensional_eigenspace :
    FiniteDimensional ℂ
      (Module.End.eigenspace backflowOperator.toLinearMap (brackenMelloyConstant : ℂ)) :=
  brackenMelloyConstant_discrete.2.2

theorem brackenMelloyConstant_le_one : brackenMelloyConstant ≤ 1 :=
  (Real.le_norm_self _).trans
    ((spectrum.norm_le_norm_of_mem brackenMelloyConstant_mem_spectrum).trans
      norm_backflowOperator_le_one)

/-- The existence statement of Theorem 1.1, with the specific spectral maximum. -/
theorem exists_backflow_maximal_eigenvector :
    ∃ f : H, f ≠ 0 ∧ backflowOperator f = (brackenMelloyConstant : ℂ) • f := by
  obtain ⟨f, hf⟩ := brackenMelloyConstant_hasEigenvalue.exists_hasEigenvector
  exact ⟨f, hf.2, Module.End.mem_eigenspace_iff.mp hf.1⟩

end BrackenMelloy
