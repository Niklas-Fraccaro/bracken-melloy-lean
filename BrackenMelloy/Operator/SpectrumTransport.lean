module

public import BrackenMelloy.Operator.Definition
public import BrackenMelloy.Spectral.IntervalSpectrum
public import BrackenMelloy.Localization.TailCross

/-! # The real spectrum under logarithmic unitary equivalence -/

@[expose] public section

noncomputable section

open Set

namespace BrackenMelloy

theorem spectrum_backflowOperator :
    spectrum ℝ backflowOperator = spectrum ℝ logOperator := by
  exact AlgEquiv.spectrum_eq
    (logCoordinates.symm.conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ) logOperator

/-- The full interval belongs to the actual operator's spectrum. -/
theorem interval_subset_spectrum_backflowOperator :
    Icc (-1 : ℝ) 0 ⊆ spectrum ℝ backflowOperator := by
  rw [spectrum_backflowOperator]
  apply interval_subset_spectrum_of_tail_cross_bound
  intro α hα
  exact norm_logQ_tailWeight_logP_le α hα.le

/-- The Bracken–Melloy constant, defined from the real spectrum of the actual operator. -/
def brackenMelloyConstant : ℝ := sSup (spectrum ℝ backflowOperator)

end BrackenMelloy
