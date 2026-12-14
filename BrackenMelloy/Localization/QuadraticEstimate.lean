module

public import BrackenMelloy.Operator.Multipliers

/-! # The two-contraction quadratic estimate

This proves the block estimate of §2.2 directly in the Hilbert space, avoiding
a separate matrix or product-Hilbert-space construction.
-/

@[expose] public section

noncomputable section

open scoped ComplexInnerProductSpace

namespace BrackenMelloy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The row of two adjoint contractions has squared norm at most `1+δ`
when their mixed product has norm at most `δ`. -/
theorem norm_adjoint_sum_sq_le
    (S₁ S₂ : E →L[ℂ] E) {δ : ℝ} (hδ : 0 ≤ δ)
    (h₁ : ‖S₁‖ ≤ 1) (h₂ : ‖S₂‖ ≤ 1)
    (hcross : ‖S₁ * star S₂‖ ≤ δ) (v w : E) :
    ‖star S₁ v + star S₂ w‖ ^ 2 ≤ (1 + δ) * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have hv : ‖star S₁ v‖ ≤ ‖v‖ := by
    calc
      _ ≤ ‖star S₁‖ * ‖v‖ := (star S₁).le_opNorm _
      _ ≤ ‖v‖ := by rw [norm_star]; simpa using mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  have hw : ‖star S₂ w‖ ≤ ‖w‖ := by
    calc
      _ ≤ ‖star S₂‖ * ‖w‖ := (star S₂).le_opNorm _
      _ ≤ ‖w‖ := by rw [norm_star]; simpa using mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
  have hi : RCLike.re (inner ℂ (star S₁ v) (star S₂ w)) ≤ δ * ‖v‖ * ‖w‖ := by
    rw [ContinuousLinearMap.star_eq_adjoint S₁, ContinuousLinearMap.adjoint_inner_left]
    calc
      _ ≤ ‖v‖ * ‖S₁ (star S₂ w)‖ := re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖v‖ * (‖S₁ * star S₂‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((S₁ * star S₂).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖v‖ * (δ * ‖w‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcross (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  rw [norm_add_sq (𝕜 := ℂ)]
  have hv2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hw2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  nlinarith [mul_nonneg hδ (sq_nonneg (‖v‖ - ‖w‖))]

/-- The exact estimate used in tail localization. -/
theorem norm_sq_sum_le_of_mixed_product
    (S₁ S₂ : E →L[ℂ] E) {δ : ℝ} (hδ : 0 ≤ δ)
    (h₁ : ‖S₁‖ ≤ 1) (h₂ : ‖S₂‖ ≤ 1)
    (hcross : ‖S₁ * star S₂‖ ≤ δ) (u : E) :
    ‖S₁ u‖ ^ 2 + ‖S₂ u‖ ^ 2 ≤ (1 + δ) * ‖u‖ ^ 2 := by
  let t : ℝ := ‖S₁ u‖ ^ 2 + ‖S₂ u‖ ^ 2
  let z : E := star S₁ (S₁ u) + star S₂ (S₂ u)
  have ht : 0 ≤ t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hinner : RCLike.re (inner ℂ u z) = t := by
    dsimp [z, t]
    rw [inner_add_right, Complex.add_re, ContinuousLinearMap.star_eq_adjoint S₁,
      ContinuousLinearMap.star_eq_adjoint S₂,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    norm_cast
  have hcs : t ≤ ‖u‖ * ‖z‖ := by rw [← hinner]; exact re_inner_le_norm (𝕜 := ℂ) _ _
  have hz : ‖z‖ ^ 2 ≤ (1 + δ) * t := norm_adjoint_sum_sq_le S₁ S₂ hδ h₁ h₂ hcross _ _
  have hs : t ^ 2 ≤ ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ ht hcs 2
  have hmul := mul_le_mul_of_nonneg_left hz (sq_nonneg ‖u‖)
  change t ≤ (1 + δ) * ‖u‖ ^ 2
  by_cases ht0 : t = 0
  · rw [ht0]
    positivity
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    apply le_of_mul_le_mul_left (a := t) _ htpos
    calc
      t * t = t ^ 2 := by ring
      _ ≤ ‖u‖ ^ 2 * ‖z‖ ^ 2 := hs
      _ ≤ ‖u‖ ^ 2 * ((1 + δ) * t) := hmul
      _ = t * ((1 + δ) * ‖u‖ ^ 2) := by ring

end BrackenMelloy
