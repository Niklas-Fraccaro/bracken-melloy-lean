module

public import BrackenMelloy.Localization.RootMultipliers
public import BrackenMelloy.Localization.StrongMultipliers
public import BrackenMelloy.Operator.FourierCompatibility

/-! # The bounded Fourier factorization of the tail cross operator -/

@[expose] public section

noncomputable section

open MeasureTheory Filter SchwartzMap FourierTransform
open scoped Topology ENNReal

namespace BrackenMelloy

private theorem norm_fourierPhase (s x : ℝ) :
    ‖Complex.exp (-(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- Fourier multiplication against an inverse Fourier integral. Only the two
untransformed functions need to be integrable. -/
theorem fourier_mul_fourierInv {v g : ℝ → ℂ} (hv : Integrable v) (hg : Integrable g) (s : ℝ) :
    𝓕 (fun x ↦ v x * 𝓕⁻ g x) s = ∫ t : ℝ, 𝓕 v (s - t) * g t := by
  let vs : ℝ → ℂ := fun x ↦
    Complex.exp (-(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) * (x : ℂ)) * v x
  have hvs : Integrable vs := hv.bdd_mul
    (by fun_prop : Continuous (fun x : ℝ ↦
      Complex.exp (-(2 * Real.pi : ℝ) * Complex.I * (s : ℂ) * (x : ℂ)))).aestronglyMeasurable
    (.of_forall fun x ↦ (norm_fourierPhase s x).le)
  have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    apply LinearMap.ext₂
    intro x y
    change -(inner ℝ y x) = -(inner ℝ x y)
    rw [real_inner_comm]
  have hswap : (∫ x : ℝ, 𝓕⁻ g x * vs x) = ∫ t : ℝ, g t * 𝓕⁻ vs t := by
    simpa only [ContinuousLinearMap.mul_apply', hflip] using!
      VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.mul ℂ ℂ) (μ := volume) (ν := volume) (L := -innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner.neg hg hvs
  have hmod (t : ℝ) : 𝓕⁻ vs t = 𝓕 v (s - t) := by
    rw [Real.fourierInv_eq_fourier_neg, fourier_eq_integral_exponential,
      fourier_eq_integral_exponential]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only [vs]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  calc
    _ = ∫ x : ℝ, 𝓕⁻ g x * vs x := by
      rw [fourier_eq_integral_exponential]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by dsimp only [vs]; ring
    _ = ∫ t : ℝ, g t * 𝓕⁻ vs t := hswap
    _ = _ := by simp only [hmod, mul_comm]

/-- Kernel formula for a bounded Fourier sandwich on an integrable L² input. -/
theorem fourier_sandwich_coeFn
    (l v r : ℝ → ℂ) (hl : MemLp l ∞ volume) (hvTop : MemLp v ∞ volume)
    (hr : MemLp r ∞ volume) (hv : Integrable v) (f : LogH)
    (hf : Integrable (f : ℝ → ℂ)) :
    (mulL2 l hl (fourierL2 (mulL2 v hvTop (fourierL2.symm (mulL2 r hr f)))) : ℝ → ℂ)
      =ᵐ[volume] fun s ↦ ∫ t : ℝ, (l s * 𝓕 v (s - t) * r t) * f t := by
  let g : LogH := mulL2 r hr f
  let graw : ℝ → ℂ := fun t ↦ r t * f t
  have hgraw : Integrable graw := hf.mul_of_top_right hr
  have hgcoe : (g : ℝ → ℂ) =ᵐ[volume] graw := mulL2_coeFn r hr f
  have hg : Integrable (g : ℝ → ℂ) := hgraw.congr hgcoe.symm
  have hinv : (fourierL2.symm g : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ graw :=
    (fourierL2_symm_coeFn_of_integrable g hg).trans
      (.of_forall fun x ↦ Real.fourierInv_congr_ae hgcoe x)
  have hginvcont : Continuous (𝓕⁻ graw) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂.neg hgraw
  have hrawprod : Integrable (fun x ↦ v x * 𝓕⁻ graw x) :=
    hv.mul_bdd hginvcont.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.fourierInv_eq_fourier_neg]
      exact Real.norm_fourier_le_integral_norm graw (-x))
  have hprodcoe : (mulL2 v hvTop (fourierL2.symm g) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ v x * 𝓕⁻ graw x := by
    filter_upwards [mulL2_coeFn v hvTop (fourierL2.symm g), hinv] with x hx hi
    rw [hx, hi]
  have hprod : Integrable (mulL2 v hvTop (fourierL2.symm g) : ℝ → ℂ) :=
    hrawprod.congr hprodcoe.symm
  have hF : (fourierL2 (mulL2 v hvTop (fourierL2.symm g)) : ℝ → ℂ) =ᵐ[volume]
      𝓕 (fun x ↦ v x * 𝓕⁻ graw x) :=
    (fourierL2_coeFn_of_integrable _ hprod).trans
      (.of_forall fun s ↦ Real.fourier_congr_ae hprodcoe s)
  filter_upwards [mulL2_coeFn l hl (fourierL2 (mulL2 v hvTop (fourierL2.symm g))), hF]
    with s hs hFs
  rw [hs, hFs, fourier_mul_fourierInv hv hgraw, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun t ↦ by dsimp only [graw]; ring

private theorem fourier_sandwich_apply_eq_of_kernel_eq
    (l v r l' v' r' : ℝ → ℂ)
    (hl : MemLp l ∞ volume) (hvTop : MemLp v ∞ volume) (hr : MemLp r ∞ volume)
    (hl' : MemLp l' ∞ volume) (hv'Top : MemLp v' ∞ volume) (hr' : MemLp r' ∞ volume)
    (hv : Integrable v) (hv' : Integrable v')
    (hkernel : ∀ s t : ℝ, l s * 𝓕 v (s - t) * r t = l' s * 𝓕 v' (s - t) * r' t)
    (f : LogH) (hf : Integrable (f : ℝ → ℂ)) :
    mulL2 l hl (fourierL2 (mulL2 v hvTop (fourierL2.symm (mulL2 r hr f)))) =
      mulL2 l' hl' (fourierL2 (mulL2 v' hv'Top (fourierL2.symm (mulL2 r' hr' f)))) := by
  apply Lp.ext
  filter_upwards [fourier_sandwich_coeFn l v r hl hvTop hr hv f hf,
    fourier_sandwich_coeFn l' v' r' hl' hv'Top hr' hv' f hf] with s hs hs'
  rw [hs, hs']
  exact integral_congr_ae (.of_forall fun t ↦ congrArg (· * f t) (hkernel s t))

private theorem dense_integrable_LogH : Dense {f : LogH | Integrable (f : ℝ → ℂ)} := by
  have hd : Dense (Set.range (SchwartzMap.toLpCLM ℝ (E := ℝ) ℂ 2 volume)) :=
    SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
      (μ := volume) ENNReal.ofNat_ne_top
  apply hd.mono
  rintro f ⟨ψ, rfl⟩
  exact ψ.integrable.congr (ψ.coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0)).symm

/-- Equality of the Fourier kernels identifies two bounded sandwiches.
Integrable L² inputs are sufficient, by the density of Schwartz functions. -/
theorem fourier_sandwich_eq_of_kernel_eq
    (l v r l' v' r' : ℝ → ℂ)
    (hl : MemLp l ∞ volume) (hvTop : MemLp v ∞ volume) (hr : MemLp r ∞ volume)
    (hl' : MemLp l' ∞ volume) (hv'Top : MemLp v' ∞ volume) (hr' : MemLp r' ∞ volume)
    (hv : Integrable v) (hv' : Integrable v')
    (hkernel : ∀ s t : ℝ, l s * 𝓕 v (s - t) * r t = l' s * 𝓕 v' (s - t) * r' t) :
    fourierMultiplier l hl * mulL2 v hvTop * fourierMultiplier r hr =
      fourierMultiplier l' hl' * mulL2 v' hv'Top * fourierMultiplier r' hr' := by
  have hfreq (f : LogH) :
      mulL2 l hl (fourierL2 (mulL2 v hvTop (fourierL2.symm (mulL2 r hr f)))) =
        mulL2 l' hl' (fourierL2 (mulL2 v' hv'Top (fourierL2.symm (mulL2 r' hr' f)))) := by
    have hclosed : IsClosed {g : LogH |
        mulL2 l hl (fourierL2 (mulL2 v hvTop (fourierL2.symm (mulL2 r hr g)))) =
          mulL2 l' hl' (fourierL2 (mulL2 v' hv'Top (fourierL2.symm (mulL2 r' hr' g))))} := by
      apply isClosed_eq
      · exact (mulL2 l hl).continuous.comp (fourierL2.continuous.comp
          ((mulL2 v hvTop).continuous.comp (fourierL2.symm.continuous.comp (mulL2 r hr).continuous)))
      · exact (mulL2 l' hl').continuous.comp (fourierL2.continuous.comp
          ((mulL2 v' hv'Top).continuous.comp (fourierL2.symm.continuous.comp (mulL2 r' hr').continuous)))
    have hinc : {g : LogH | Integrable (g : ℝ → ℂ)} ⊆ {g : LogH |
        mulL2 l hl (fourierL2 (mulL2 v hvTop (fourierL2.symm (mulL2 r hr g)))) =
          mulL2 l' hl' (fourierL2 (mulL2 v' hv'Top (fourierL2.symm (mulL2 r' hr' g))))} :=
      fun g hg ↦ fourier_sandwich_apply_eq_of_kernel_eq l v r l' v' r'
        hl hvTop hr hl' hv'Top hr' hv hv' hkernel g hg
    have hall := hclosed.closure_subset_iff.mpr hinc
    rw [dense_integrable_LogH.closure_eq] at hall
    exact hall (Set.mem_univ f)
  apply ContinuousLinearMap.ext
  intro f
  apply fourierL2.injective
  change fourierL2 (fourierMultiplier l hl (mulL2 v hvTop (fourierMultiplier r hr f))) =
    fourierL2 (fourierMultiplier l' hl' (mulL2 v' hv'Top (fourierMultiplier r' hr' f)))
  simpa only [fourierMultiplier_apply,
    LinearIsometryEquiv.apply_symm_apply] using hfreq (fourierL2 f)

/-- Exact bounded factorization after the Fourier contour shift. -/
theorem regularizedCross_eq_shifted (α ε : ℝ) (hα : 0 ≤ α) (hε : 0 < ε) :
    aRootMultiplier * regularizedTailMultiplier α ε hα hε.le * bRootMultiplier =
      shiftedTailOperator α ε hα := by
  unfold aRootMultiplier bRootMultiplier regularizedTailMultiplier shiftedTailOperator
    leftShiftMultiplier rightShiftMultiplier
  refine fourier_sandwich_eq_of_kernel_eq _ _ _ _ _ _ _ _ _ _ _ _
    (integrable_regularizedTailSymbol hα hε) (integrable_shiftedTailSymbol hα hε) ?_
  intro s t
  rw [fourier_regularizedTailSymbol hα hε]
  have he : Real.exp (-(Real.pi ^ 2 * (s - t) / 2)) =
      Real.exp (-(Real.pi ^ 2 * s / 2)) * Real.exp (Real.pi ^ 2 * t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  simp only [aRootSymbol, bRootSymbol, leftShiftSymbol, rightShiftSymbol, Complex.ofReal_mul]
  ring

theorem norm_regularizedCross_le (α ε : ℝ) (hα : 0 ≤ α) (hε : 0 < ε) :
    ‖aRootMultiplier * regularizedTailMultiplier α ε hα hε.le * bRootMultiplier‖ ≤ α / 2 := by
  rw [regularizedCross_eq_shifted α ε hα hε]
  exact norm_shiftedTailOperator_le α ε hα

/-- The unregularized cross operator `sqrt(a)(D) M_v sqrt(b)(D)`. -/
def tailCrossOperator (α : ℝ) (hα : 0 ≤ α) : LogH →L[ℂ] LogH :=
  aRootMultiplier * tailMultiplier α hα * bRootMultiplier

/-- The uniform regularized estimates pass to the actual tail multiplier. -/
theorem norm_tailCrossOperator_le (α : ℝ) (hα : 0 ≤ α) :
    ‖tailCrossOperator α hα‖ ≤ α / 2 := by
  apply norm_le_of_strong_limit
    (fun n ↦ aRootMultiplier *
      regularizedTailMultiplier α (regularization n) hα (regularization_pos n).le * bRootMultiplier)
    (tailCrossOperator α hα) (by positivity)
  · intro n
    exact norm_regularizedCross_le α (regularization n) hα (regularization_pos n)
  · intro f
    exact aRootMultiplier.continuous.continuousAt.tendsto.comp
      (tendsto_regularizedTailMultiplier α hα (bRootMultiplier f))

/-- The same bound with `a` and `b` in place of their square roots, useful
for constructing approximate eigenvectors in the negative spectral interval. -/
theorem norm_aFourier_tailMultiplier_bFourier_le (α : ℝ) (hα : 0 ≤ α) :
    ‖aFourier * tailMultiplier α hα * bFourier‖ ≤ α / 2 := by
  have heq : aFourier * tailMultiplier α hα * bFourier =
      aRootMultiplier * tailCrossOperator α hα * bRootMultiplier := by
    rw [tailCrossOperator]
    conv_lhs => rw [← aRootMultiplier_mul_self, ← bRootMultiplier_mul_self]
    simp only [mul_assoc]
  rw [heq]
  calc
    _ ≤ ‖aRootMultiplier‖ * ‖tailCrossOperator α hα‖ * ‖bRootMultiplier‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * (α / 2) * 1 := mul_le_mul
      (mul_le_mul norm_aRootMultiplier_le_one (norm_tailCrossOperator_le α hα)
        (norm_nonneg _) zero_le_one)
      norm_bRootMultiplier_le_one (norm_nonneg _) (by positivity)
    _ = _ := by ring

end BrackenMelloy
