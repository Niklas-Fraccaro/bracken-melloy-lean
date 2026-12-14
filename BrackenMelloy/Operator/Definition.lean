module

public import BrackenMelloy.Operator.Multipliers
public import BrackenMelloy.Operator.LogCoordinates

/-!
# The bounded half-line operator defined by the Fourier model

This is the explicit conjugate of the logarithmic-coordinate operator. The
agreement with the oscillatory integral kernel is a separate theorem; the
present file constructs the operator and proves its operator-theoretic bounds.
-/

@[expose] public section

noncomputable section

namespace BrackenMelloy

/-- The operator on the half-line obtained from the explicit Fourier model. -/
def backflowOperator : H →L[ℂ] H :=
  logCoordinates.symm.conjStarAlgEquiv logOperator

theorem backflowOperator_apply (f : H) :
    backflowOperator f = logCoordinates.symm (logOperator (logCoordinates f)) := rfl

theorem logCoordinates_backflowOperator (f : H) :
    logCoordinates (backflowOperator f) = logOperator (logCoordinates f) := by
  simp [backflowOperator_apply]

theorem backflowOperator_isSelfAdjoint : IsSelfAdjoint backflowOperator :=
  logOperator_isSelfAdjoint.map logCoordinates.symm.conjStarAlgEquiv

theorem neg_one_le_backflowOperator : -1 ≤ backflowOperator := by
  have h := (map_le_map_iff logCoordinates.symm.conjStarAlgEquiv).2 neg_one_le_logOperator
  simpa [backflowOperator] using h

theorem backflowOperator_le_one : backflowOperator ≤ 1 := by
  have h := (map_le_map_iff logCoordinates.symm.conjStarAlgEquiv).2 logOperator_le_one
  simpa [backflowOperator] using h

theorem norm_backflowOperator_le_one : ‖backflowOperator‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [backflowOperator_apply, logCoordinates.symm.norm_map, one_mul]
  calc
    ‖logOperator (logCoordinates f)‖ ≤ ‖logOperator‖ * ‖logCoordinates f‖ :=
      logOperator.le_opNorm _
    _ ≤ 1 * ‖logCoordinates f‖ := mul_le_mul_of_nonneg_right norm_logOperator_le_one (norm_nonneg _)
    _ = ‖f‖ := by simp

end BrackenMelloy
