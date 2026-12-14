module

public import BrackenMelloy.Operator.KernelRealization
public import BrackenMelloy.Complex.CauchyWronskian
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Simplicity for operators with the Bracken–Melloy kernel

Once the bounded operator has been identified with the actual kernel, every
nonzero eigenspace has dimension at most one.  The proof uses the canonical
entire representative and evaluation at the origin.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BrackenMelloy

theorem IsKernelOperator.eigenfunction_kernel_equation {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) {f : H}
    (hf : B f = c • f) (z : ℂ) :
    (∫ q : ℝ, kernelComplex z q * eigenfunctionRepresentative c f (q : ℂ)
      ∂halfLineMeasure) = c * eigenfunctionRepresentative c f z := by
  have hrep := hB.entire_eigenfunction hc hf
  calc
    _ = entireKernelIntegral f z := by
      apply integral_congr_ae
      filter_upwards [hrep.2] with q hq
      rw [hq]
    _ = _ := by
      simp only [eigenfunctionRepresentative, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

theorem IsKernelOperator.eigenfunction_origin_ne_zero {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) {f : H}
    (hf : B f = c • f) (hf0 : f ≠ 0) :
    eigenfunctionRepresentative c f 0 ≠ 0 := by
  have hrep := hB.entire_eigenfunction hc hf
  have hLp : MemLp (fun q : ℝ => eigenfunctionRepresentative c f (q : ℂ))
      2 halfLineMeasure := (memLp_congr_ae hrep.2).mpr (Lp.memLp f)
  have hnonzero : eigenfunctionRepresentative c f ≠ 0 := by
    intro hzero
    apply hf0
    apply Lp.ext
    filter_upwards [hrep.2, Lp.coeFn_zero ℂ 2 halfLineMeasure] with q hq hzq
    rw [← hq, hzq]
    exact congrFun hzero (q : ℂ)
  exact ComplexAnalysis.origin_ne_zero_of_kernel_eigenfunction hrep.1 hLp
    (hB.eigenfunction_kernel_equation hc hf) hnonzero hc

theorem IsKernelOperator.eigenfunctionEvaluation_ne_zero {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) {f : H}
    (hf : B f = c • f) (hf0 : f ≠ 0) : eigenfunctionEvaluation c 0 f ≠ 0 := by
  rw [eigenfunctionEvaluation_apply]
  exact hB.eigenfunction_origin_ne_zero hc hf hf0

/-- Restriction of the bounded evaluation functional to an eigenspace. -/
def eigenspaceEvaluation (B : H →L[ℂ] H) (c z : ℂ) :
    Module.End.eigenspace B.toLinearMap c →ₗ[ℂ] ℂ :=
  (eigenfunctionEvaluation c z).toLinearMap.domRestrict (Module.End.eigenspace B.toLinearMap c)

@[simp] theorem eigenspaceEvaluation_apply (B : H →L[ℂ] H) (c z : ℂ)
    (f : Module.End.eigenspace B.toLinearMap c) :
    eigenspaceEvaluation B c z f = eigenfunctionEvaluation c z (f : H) := rfl

/-- Evaluation at zero distinguishes all vectors in any nonzero eigenspace. -/
theorem IsKernelOperator.eigenspaceEvaluation_injective {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (eigenspaceEvaluation B c 0) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  apply Subtype.ext
  by_contra hnonzero
  exact hB.eigenfunctionEvaluation_ne_zero hc
    (Module.End.mem_eigenspace_iff.mp f.property) hnonzero hf

theorem IsKernelOperator.finiteDimensional_eigenspace {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) :
    FiniteDimensional ℂ (Module.End.eigenspace B.toLinearMap c) :=
  FiniteDimensional.of_injective (eigenspaceEvaluation B c 0)
    (hB.eigenspaceEvaluation_injective hc)

/-- No assumption of existence of an eigenvector is needed for this bound. -/
theorem IsKernelOperator.finrank_eigenspace_le_one {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace B.toLinearMap c) ≤ 1 := by
  simpa only [Module.finrank_self] using
    LinearMap.finrank_le_finrank_of_injective (hB.eigenspaceEvaluation_injective hc)

/-- Every nonzero eigenvalue is simple. -/
theorem IsKernelOperator.finrank_eigenspace_eq_one {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0)
    (hEigen : Module.End.HasEigenvalue B.toLinearMap c) :
    Module.finrank ℂ (Module.End.eigenspace B.toLinearMap c) = 1 := by
  let := hB.finiteDimensional_eigenspace hc
  let : Nontrivial (Module.End.eigenspace B.toLinearMap c) :=
    Submodule.nontrivial_iff_ne_bot.mpr hEigen
  have hpos := Module.finrank_pos (R := ℂ) (M := Module.End.eigenspace B.toLinearMap c)
  have hle := hB.finrank_eigenspace_le_one hc
  omega

/-- Explicit proportionality, with the ratio of values at the origin. -/
theorem IsKernelOperator.eigenvectors_proportional {B : H →L[ℂ] H}
    (hB : IsKernelOperator B) {c : ℂ} (hc : c ≠ 0) {f g : H}
    (hf : B f = c • f) (hg : B g = c • g) (hg0 : g ≠ 0) :
    f = (eigenfunctionEvaluation c 0 f / eigenfunctionEvaluation c 0 g) • g := by
  let a := eigenfunctionEvaluation c 0 f / eigenfunctionEvaluation c 0 g
  have hfmem : f ∈ Module.End.eigenspace B.toLinearMap c := Module.End.mem_eigenspace_iff.mpr hf
  have hgmem : g ∈ Module.End.eigenspace B.toLinearMap c := Module.End.mem_eigenspace_iff.mpr hg
  have hamem : a • g ∈ Module.End.eigenspace B.toLinearMap c :=
    (Module.End.eigenspace B.toLinearMap c).smul_mem a hgmem
  have heq : eigenspaceEvaluation B c 0 ⟨f, hfmem⟩ =
      eigenspaceEvaluation B c 0 ⟨a • g, hamem⟩ := by
    simp only [eigenspaceEvaluation_apply, map_smul, smul_eq_mul]
    dsimp [a]
    rw [div_mul_cancel₀ _ (hB.eigenfunctionEvaluation_ne_zero hc hg hg0)]
  exact congrArg Subtype.val (hB.eigenspaceEvaluation_injective hc heq)

end BrackenMelloy
