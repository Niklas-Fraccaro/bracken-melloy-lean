module

public import BrackenMelloy.KernelBounds
public import BrackenMelloy.Analysis.IntegralOperatorCompact
public import BrackenMelloy.Operator.Multipliers

/-!
# Local compactness of the actual Bracken–Melloy kernel

The kernel cut off in its first variable belongs to the product L² space.
Consequently it defines a compact operator. The identification with `E_M B`
is proved for every bounded operator that satisfies the actual kernel formula;
no bounded extension is postulated or manufactured in this file.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology ENNReal

namespace BrackenMelloy

local instance : SigmaFinite halfLineMeasure := by
  unfold halfLineMeasure
  infer_instance

/-- Restriction of the first kernel variable to the finite interval `(0,M)`. -/
def localKernel (M : ℝ) : ℝ × ℝ → ℂ :=
  (Prod.fst ⁻¹' Ioo 0 M).indicator
    (fun x ↦ kernelComplex (x.1 : ℂ) (x.2 : ℂ))

theorem measurable_localKernel (M : ℝ) : Measurable (localKernel M) := by
  apply Measurable.indicator _ (measurableSet_Ioo.preimage measurable_fst)
  exact (continuous_kernelComplex.comp
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd))).measurable

/-- The first-variable cutoff of the actual kernel is square integrable. -/
theorem memLp_localKernel (M : ℝ) (hM : 0 ≤ M) :
    MemLp (localKernel M) 2 (halfLineMeasure.prod halfLineMeasure) := by
  obtain ⟨C, hC, hbound⟩ := kernelComplex_uniform_bound M hM
  have hfinite : halfLineMeasure (Ioo (0 : ℝ) M) ≠ ∞ := by
    unfold halfLineMeasure
    exact measure_Ioo_lt_top.ne
  have hfirst : Integrable ((Ioo (0 : ℝ) M).indicator (fun _ ↦ C ^ 2))
      halfLineMeasure :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const hfinite)
  have hsecond : Integrable (fun q : ℝ ↦ ((1 + q)⁻¹) ^ 2) halfLineMeasure :=
    (memLp_two_iff_integrable_sq memLp_inv_one_add.aestronglyMeasurable).mp
      memLp_inv_one_add
  have hq : ∀ᵐ x ∂halfLineMeasure.prod halfLineMeasure, 0 < x.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := halfLineMeasure) (ν := halfLineMeasure)).ae
      (show ∀ᵐ q ∂halfLineMeasure, q ∈ Ioi (0 : ℝ) from
        ae_restrict_mem measurableSet_Ioi)
  apply (memLp_two_iff_integrable_sq_norm (measurable_localKernel M).aestronglyMeasurable).mpr
  apply (hfirst.mul_prod hsecond).mono'
    ((measurable_localKernel M).aestronglyMeasurable.norm.pow 2)
  filter_upwards [hq] with x hxq
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hxp : x.1 ∈ Ioo (0 : ℝ) M
  · have hnormp : ‖(x.1 : ℂ)‖ ≤ M := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxp.1]
      exact hxp.2.le
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (hbound (x.1 : ℂ) hnormp x.2 hxq) 2
    simpa [localKernel, hxp, div_eq_mul_inv, mul_pow] using h
  · simp [localKernel, hxp]

/-- The truncated kernel as an L² equivalence class on the product space. -/
def localKernelLp (M : ℝ) (hM : 0 ≤ M) :
    Lp ℂ 2 (halfLineMeasure.prod halfLineMeasure) :=
  (memLp_localKernel M hM).toLp (localKernel M)

/-- The compact integral operator belonging to the truncated kernel. -/
def localKernelOperator (M : ℝ) (hM : 0 ≤ M) : H →L[ℂ] H :=
  Analysis.integralOperator (localKernelLp M hM)

theorem isCompactOperator_localKernelOperator (M : ℝ) (hM : 0 ≤ M) :
    IsCompactOperator (localKernelOperator M hM) :=
  Analysis.isCompactOperator_integralOperator (localKernelLp M hM)

private theorem integralOperator_toLp_coeFn
    (K : ℝ × ℝ → ℂ) (hK : MemLp K 2 (halfLineMeasure.prod halfLineMeasure)) (f : H) :
    (Analysis.integralOperator (hK.toLp K) f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p ↦ ∫ q : ℝ, K (p, q) * f q ∂halfLineMeasure := by
  refine (Analysis.integralOperator_coeFn (hK.toLp K) f).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (MemLp.coeFn_toLp hK)] with p hp
  exact integral_congr_ae (hp.mono fun q hq ↦ congrArg (fun z : ℂ ↦ z * f q) hq)

/-- The representative of the compact operator is precisely the cutoff of
the pointwise entire-kernel integral. -/
theorem localKernelOperator_coeFn (M : ℝ) (hM : 0 ≤ M) (f : H) :
    (localKernelOperator M hM f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      (Ioo 0 M).indicator (fun p ↦ entireKernelIntegral f (p : ℂ)) := by
  refine (integralOperator_toLp_coeFn (localKernel M) (memLp_localKernel M hM) f).trans ?_
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp : p ∈ Ioo (0 : ℝ) M <;>
    simp [localKernel, hp, entireKernelIntegral]

/-- The bounded scalar multiplier for the projection onto `(0,M)`. -/
def cutoffSymbol (M : ℝ) : ℝ → ℂ := (Ioo 0 M).indicator (fun _ ↦ 1)

theorem memLp_cutoffSymbol (M : ℝ) : MemLp (cutoffSymbol M) ∞ halfLineMeasure := by
  apply memLp_top_of_bound
    ((measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable) 1
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp : p ∈ Ioo (0 : ℝ) M <;> simp [hp]

/-- Multiplication by `1_(0,M)` on the actual half-line L² space. -/
def spatialCutoff (M : ℝ) : H →L[ℂ] H :=
  mulL2 (cutoffSymbol M) (memLp_cutoffSymbol M)

theorem spatialCutoff_coeFn (M : ℝ) (f : H) :
    (spatialCutoff M f : ℝ → ℂ) =ᵐ[halfLineMeasure] (Ioo 0 M).indicator f := by
  refine (mulL2_coeFn (cutoffSymbol M) (memLp_cutoffSymbol M) f).trans ?_
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp : p ∈ Ioo (0 : ℝ) M <;> simp [cutoffSymbol, hp]

theorem spatialCutoff_isSelfAdjoint (M : ℝ) : IsSelfAdjoint (spatialCutoff M) := by
  apply mulL2_isSelfAdjoint
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp : p ∈ Ioo (0 : ℝ) M <;> simp [cutoffSymbol, hp]

theorem spatialCutoff_norm_le_one (M : ℝ) : ‖spatialCutoff M‖ ≤ 1 := by
  apply mulL2_norm_le (cutoffSymbol M) (memLp_cutoffSymbol M) zero_le_one
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp : p ∈ Ioo (0 : ℝ) M <;> simp [cutoffSymbol, hp]

/-- Kernel agreement identifies the first-variable truncation with `E_M B`. -/
theorem spatialCutoff_mul_eq_localKernelOperator
    {B : H →L[ℂ] H}
    (hB : ∀ f : H, (B f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p ↦ entireKernelIntegral f (p : ℂ))
    (M : ℝ) (hM : 0 ≤ M) :
    spatialCutoff M * B = localKernelOperator M hM := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  refine (spatialCutoff_coeFn M (B f)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (localKernelOperator_coeFn M hM f).symm
  filter_upwards [hB f] with p hp
  by_cases hpm : p ∈ Ioo (0 : ℝ) M <;> simp [hpm, hp]

/-- The local compactness statement of §3.1, once a bounded operator has
been identified with the actual kernel. -/
theorem isCompactOperator_spatialCutoff_mul
    {B : H →L[ℂ] H}
    (hB : ∀ f : H, (B f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p ↦ entireKernelIntegral f (p : ℂ))
    (M : ℝ) (hM : 0 ≤ M) :
    IsCompactOperator (spatialCutoff M * B) := by
  rw [spatialCutoff_mul_eq_localKernelOperator hB M hM]
  exact isCompactOperator_localKernelOperator M hM

/-- Restriction in the second variable, obtained by swapping the symmetric kernel. -/
def columnLocalKernel (M : ℝ) : ℝ × ℝ → ℂ := localKernel M ∘ Prod.swap

theorem memLp_columnLocalKernel (M : ℝ) (hM : 0 ≤ M) :
    MemLp (columnLocalKernel M) 2 (halfLineMeasure.prod halfLineMeasure) :=
  (memLp_localKernel M hM).comp_measurePreserving Measure.measurePreserving_swap

/-- The compact integral operator belonging to the second-variable cutoff. -/
def columnLocalKernelOperator (M : ℝ) (hM : 0 ≤ M) : H →L[ℂ] H :=
  Analysis.integralOperator ((memLp_columnLocalKernel M hM).toLp (columnLocalKernel M))

theorem isCompactOperator_columnLocalKernelOperator (M : ℝ) (hM : 0 ≤ M) :
    IsCompactOperator (columnLocalKernelOperator M hM) :=
  Analysis.isCompactOperator_integralOperator _

theorem columnLocalKernelOperator_coeFn (M : ℝ) (hM : 0 ≤ M) (f : H) :
    (columnLocalKernelOperator M hM f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p ↦ ∫ q : ℝ, kernelComplex (p : ℂ) (q : ℂ) *
        (Ioo 0 M).indicator f q ∂halfLineMeasure := by
  refine (integralOperator_toLp_coeFn (columnLocalKernel M)
    (memLp_columnLocalKernel M hM) f).trans ?_
  apply Filter.Eventually.of_forall
  intro p
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  by_cases hq : q ∈ Ioo (0 : ℝ) M <;>
    simp [columnLocalKernel, localKernel, hq, kernel_symmetric]

theorem mul_spatialCutoff_eq_columnLocalKernelOperator
    {B : H →L[ℂ] H}
    (hB : ∀ f : H, (B f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p ↦ entireKernelIntegral f (p : ℂ))
    (M : ℝ) (hM : 0 ≤ M) :
    B * spatialCutoff M = columnLocalKernelOperator M hM := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  refine (hB (spatialCutoff M f)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (columnLocalKernelOperator_coeFn M hM f).symm
  apply Filter.Eventually.of_forall
  intro p
  exact integral_congr_ae ((spatialCutoff_coeFn M f).mono
    fun q hq ↦ congrArg (fun z : ℂ ↦ kernelComplex (p : ℂ) (q : ℂ) * z) hq)

theorem isCompactOperator_mul_spatialCutoff
    {B : H →L[ℂ] H}
    (hB : ∀ f : H, (B f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p ↦ entireKernelIntegral f (p : ℂ))
    (M : ℝ) (hM : 0 ≤ M) :
    IsCompactOperator (B * spatialCutoff M) := by
  rw [mul_spatialCutoff_eq_columnLocalKernelOperator hB M hM]
  exact isCompactOperator_columnLocalKernelOperator M hM

/-- The tail compression `F_M B F_M`, with `F_M = 1 - E_M`. -/
def tailCompression (B : H →L[ℂ] H) (M : ℝ) : H →L[ℂ] H :=
  (1 - spatialCutoff M) * B * (1 - spatialCutoff M)

theorem tailCompression_isSelfAdjoint {B : H →L[ℂ] H}
    (hB : IsSelfAdjoint B) (M : ℝ) : IsSelfAdjoint (tailCompression B M) := by
  have hF : IsSelfAdjoint ((1 : H →L[ℂ] H) - spatialCutoff M) :=
    IsSelfAdjoint.sub (R := H →L[ℂ] H) (IsSelfAdjoint.one _) (spatialCutoff_isSelfAdjoint M)
  change star (tailCompression B M) = tailCompression B M
  simp only [tailCompression, star_mul, hF.star_eq, hB.star_eq, mul_assoc]

/-- Local compactness in both variables gives the compact difference used in §3.1. -/
theorem isCompactOperator_sub_tailCompression
    {B : H →L[ℂ] H}
    (hB : ∀ f : H, (B f : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p ↦ entireKernelIntegral f (p : ℂ))
    (M : ℝ) (hM : 0 ≤ M) :
    IsCompactOperator (B - tailCompression B M) := by
  have hleft := isCompactOperator_spatialCutoff_mul hB M hM
  have hright := isCompactOperator_mul_spatialCutoff hB M hM
  have hboth : IsCompactOperator (spatialCutoff M * B * spatialCutoff M) :=
    hleft.comp_clm (spatialCutoff M)
  have hid : B - tailCompression B M =
      spatialCutoff M * B + B * spatialCutoff M - spatialCutoff M * B * spatialCutoff M := by
    simp only [tailCompression, sub_mul, mul_sub, one_mul, mul_one]
    abel
  rw [hid]
  exact (hleft.add hright).sub hboth

end BrackenMelloy
