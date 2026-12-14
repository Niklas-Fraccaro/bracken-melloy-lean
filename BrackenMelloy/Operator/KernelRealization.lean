module

public import BrackenMelloy.EntireRepresentatives
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Kernel realization and canonical entire eigenfunctions

`IsKernelOperator` states the actual integral formula on the half-line. It is
an explicit property, not an axiom or a definition of a substitute operator.
Existence of a bounded operator with this property is a separate theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BrackenMelloy

/-- Agreement of a bounded operator with the actual pointwise kernel integral. -/
def IsKernelOperator (B : H →L[ℂ] H) : Prop :=
  ∀ f : H, (B f : ℝ → ℂ) =ᵐ[halfLineMeasure]
    fun p => entireKernelIntegral f (p : ℂ)

/-- There is at most one bounded operator with the specified kernel action. -/
theorem IsKernelOperator.unique {B C : H →L[ℂ] H}
    (hB : IsKernelOperator B) (hC : IsKernelOperator C) : B = C := by
  apply ContinuousLinearMap.ext
  intro f
  exact Lp.ext ((hB f).trans (hC f).symm)

/-- Every image of a kernel-realizing operator has an entire representative. -/
theorem IsKernelOperator.entire_image {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) (f : H) :
    IsEntireRepresentative (B f) (entireKernelIntegral f) :=
  ⟨differentiable_entireKernelIntegral f, (hB f).symm⟩

/-- The canonical representative for an eigenfunction of nonzero eigenvalue. -/
def eigenfunctionRepresentative (c : ℂ) (f : H) (z : ℂ) : ℂ :=
  c⁻¹ * entireKernelIntegral f z

theorem IsKernelOperator.entire_eigenfunction {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) {f : H}
    (hf : B f = c • f) :
    IsEntireRepresentative f (eigenfunctionRepresentative c f) := by
  refine ⟨(differentiable_entireKernelIntegral f).const_mul c⁻¹, ?_⟩
  have heq : (c • f : H) = B f := hf.symm
  filter_upwards [hB f, Lp.coeFn_smul c f] with p hp hpf
  have hscalar : entireKernelIntegral f (p : ℂ) = c * f p := by
    rw [← hp, hf]
    exact hpf
  simp only [eigenfunctionRepresentative, hscalar, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The entire representative of a nonzero-eigenvalue eigenfunction exists
and is unique, once the operator's kernel formula has been established. -/
theorem IsKernelOperator.existsUnique_entire_eigenfunction {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) {f : H}
    (hf : B f = c • f) : ∃! F : ℂ → ℂ, IsEntireRepresentative f F := by
  refine ⟨eigenfunctionRepresentative c f, hB.entire_eigenfunction hc hf, ?_⟩
  intro F hF
  exact entireRepresentative_unique hF (hB.entire_eigenfunction hc hf)

/-- Evaluation at a complex point, as a bounded linear functional on `H`. -/
def eigenfunctionEvaluation (c z : ℂ) : H →L[ℂ] ℂ :=
  c⁻¹ • kernelIntegralCLM z

theorem eigenfunctionEvaluation_apply (c z : ℂ) (f : H) :
    eigenfunctionEvaluation c z f = eigenfunctionRepresentative c f z := by
  simp [eigenfunctionEvaluation, eigenfunctionRepresentative, kernelIntegralCLM_apply]

end BrackenMelloy
