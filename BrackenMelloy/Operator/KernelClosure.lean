module

public import BrackenMelloy.Operator.TestKernelRealization
public import BrackenMelloy.Localization.LocalCompactness
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Closing the kernel identity from the dense test domain

Each finite spatial cutoff of the integral kernel is a bounded (indeed
compact) operator. Equality of these bounded maps on the dense smooth test
domain proves equality for every L² input. A countable exhaustion then removes
the cutoff. This supplies the actual `IsKernelOperator backflowOperator`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff

namespace BrackenMelloy

abbrev CompactSmoothFunction := {f : ℝ → ℂ // HasCompactSupport f ∧ ContDiff ℝ ∞ f}

def compactSmoothToLp (f : CompactSmoothFunction) : LogH :=
  (f.2.1.toSchwartzMap f.2.2).toLp 2

/-- Smooth compactly supported functions are dense in the logarithmic L² space. -/
theorem denseRange_compactSmoothToLp : DenseRange compactSmoothToLp := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := MemLp.exist_eLpNorm_sub_le
    (by norm_num : (2 : ENNReal) ≠ ⊤) (by norm_num : (1 : ENNReal) ≤ 2) (Lp.memLp f) hε
  let d : CompactSmoothFunction := ⟨g, hg₁, hg₂⟩
  refine ⟨compactSmoothToLp d, ⟨d, rfl⟩, ?_⟩
  have heq : (f : ℝ → ℂ) - (compactSmoothToLp d : ℝ → ℂ) =ᵐ[volume]
      (f : ℝ → ℂ) - g := by
    filter_upwards [(hg₁.toSchwartzMap hg₂).coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0) volume]
      with x hx
    change f x - compactSmoothToLp d x = f x - g x
    exact congrArg (fun z : ℂ => f x - z) hx
  rw [Metric.mem_closedBall', Lp.dist_def, eLpNorm_congr_ae heq]
  grw [hg₃, ENNReal.toReal_ofReal hε.le]
  simp

/-- The dense test-domain kernel identity extends after every finite cutoff. -/
theorem spatialCutoff_backflowOperator_eq (M : ℝ) (hM : 0 ≤ M) :
    spatialCutoff M * backflowOperator = localKernelOperator M hM := by
  apply ContinuousLinearMap.ext
  intro f
  have hclosed : IsClosed {g : LogH |
      (spatialCutoff M * backflowOperator) (logCoordinates.symm g) =
        localKernelOperator M hM (logCoordinates.symm g)} := by
    apply isClosed_eq
    · exact (spatialCutoff M * backflowOperator).continuous.comp logCoordinates.symm.continuous
    · exact (localKernelOperator M hM).continuous.comp logCoordinates.symm.continuous
  have hall : ∀ g : LogH, (spatialCutoff M * backflowOperator) (logCoordinates.symm g) =
      localKernelOperator M hM (logCoordinates.symm g) := by
    intro g
    refine denseRange_compactSmoothToLp.induction_on g hclosed ?_
    intro d
    apply Lp.ext
    let v : H := logCoordinates.symm (compactSmoothToLp d)
    have htest := backflowOperator_test_kernel d.1 d.2.2 d.2.1
    filter_upwards [spatialCutoff_coeFn M (backflowOperator v),
      localKernelOperator_coeFn M hM v, htest] with p hleft hright hkernel
    change spatialCutoff M (backflowOperator v) p = localKernelOperator M hM v p
    rw [hleft, hright]
    by_cases hp : p ∈ Ioo (0 : ℝ) M
    · rw [indicator_of_mem hp, indicator_of_mem hp]
      exact hkernel
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  simpa only [logCoordinates.symm_apply_apply] using hall (logCoordinates f)

/-- The explicit Fourier-defined operator agrees with the actual Bracken–Melloy
kernel on every L² input. This theorem closes the existence gap. -/
theorem backflowOperator_isKernelOperator : IsKernelOperator backflowOperator := by
  intro f
  have hlocal (n : ℕ) : ∀ᵐ p ∂halfLineMeasure,
      p ∈ Ioo (0 : ℝ) (n + 1) →
        backflowOperator f p = entireKernelIntegral f (p : ℂ) := by
    have heq := congrArg (fun T : H →L[ℂ] H => T f)
      (spatialCutoff_backflowOperator_eq (n + 1) (by positivity))
    filter_upwards [spatialCutoff_coeFn (n + 1) (backflowOperator f),
      localKernelOperator_coeFn (n + 1) (by positivity) f] with p hleft hright
    intro hp
    have hpoint := congrArg (fun v : H => v p) heq
    change spatialCutoff (n + 1) (backflowOperator f) p =
      localKernelOperator (n + 1) (by positivity) f p at hpoint
    rw [hleft, hright, indicator_of_mem hp, indicator_of_mem hp] at hpoint
    exact hpoint
  filter_upwards [ae_all_iff.mpr hlocal,
    (show ∀ᵐ p ∂halfLineMeasure, p ∈ Ioi (0 : ℝ) from ae_restrict_mem measurableSet_Ioi)] with p hp hpos
  obtain ⟨n, hn⟩ := exists_nat_gt p
  exact hp n ⟨hpos, by exact lt_trans hn (by linarith)⟩

end BrackenMelloy
