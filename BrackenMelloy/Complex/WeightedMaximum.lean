module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Tactic

/-!
# A weighted maximum principle for entire functions

An entire function with a bound of the form

`(z.im)² * ‖f z‖ ≤ C * (1 + ‖z‖ * |z.im|)`

away from the real axis is bounded, hence constant.  The proof multiplies `f`
by `((R : ℂ)² - z²)²` on a disc of radius `R`.  The polynomial cancels the
apparent singularities at the two real points of its boundary circle.

This gives a direct maximum-principle replacement for the fractional-power
and subharmonic-function argument in Section 4.4 of the Bracken–Melloy paper.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology

namespace BrackenMelloy

namespace ComplexAnalysis

/-- The polynomial weight has exactly the required second-order zero at the
real boundary points of a circle. -/
lemma norm_weight_sq_on_circle {R : ℝ} {z : ℂ} (hz : ‖z‖ = R) :
    ‖(R : ℂ) ^ 2 - z ^ 2‖ ^ 2 = 4 * R ^ 2 * z.im ^ 2 := by
  have hsum : z.re ^ 2 + z.im ^ 2 = R ^ 2 := by
    have hs := congrArg (fun t : ℝ => t ^ 2) hz
    rw [Complex.sq_norm, Complex.normSq_apply] at hs
    nlinarith [hs]
  have hsub : R ^ 2 - z.re ^ 2 + z.im ^ 2 = 2 * z.im ^ 2 := by
    nlinarith [hsum]
  calc
    ‖(R : ℂ) ^ 2 - z ^ 2‖ ^ 2 =
        (R ^ 2 - z.re ^ 2 + z.im ^ 2) ^ 2 + (2 * z.re * z.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [pow_two,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    _ = 4 * R ^ 2 * z.im ^ 2 := by
      rw [hsub]
      nlinarith [congrArg (fun t : ℝ => 4 * t * z.im ^ 2) hsum]

/-- Extend the weighted estimate to the real axis, where its left side is zero. -/
lemma weighted_growth_on_real_axis {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, z.im ≠ 0 →
      z.im ^ 2 * ‖f z‖ ≤ C * (1 + ‖z‖ * |z.im|)) (z : ℂ) :
    z.im ^ 2 * ‖f z‖ ≤ C * (1 + ‖z‖ * |z.im|) := by
  by_cases hz : z.im = 0
  · simpa [hz] using hC
  · exact hbound z hz

/-- The weighted entire function is uniformly bounded on the closed disc.
Only the growth hypothesis away from the real axis is needed. -/
lemma weighted_norm_le_on_closedBall {f : ℂ → ℂ} {C R : ℝ}
    (hf : Differentiable ℂ f) (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hbound : ∀ z : ℂ, z.im ≠ 0 →
      z.im ^ 2 * ‖f z‖ ≤ C * (1 + ‖z‖ * |z.im|))
    {w : ℂ} (hw : w ∈ closure (ball (0 : ℂ) R)) :
    ‖((R : ℂ) ^ 2 - w ^ 2) ^ 2 * f w‖ ≤ 8 * C * R ^ 4 := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hpoly : Differentiable ℂ (fun z : ℂ =>
      ((R : ℂ) ^ 2 - z ^ 2) ^ 2 * f z) :=
    (((differentiable_id.pow 2).const_sub ((R : ℂ) ^ 2)).pow 2).mul hf
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball hpoly.diffContOnCl ?_ hw
  intro z hz
  have hzR : ‖z‖ = R := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      Metric.frontier_ball_subset_sphere hz
  have him : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans_eq hzR
  have hRi : R * |z.im| ≤ R ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left him hR0
  have hbracket : 1 + R * |z.im| ≤ 2 * R ^ 2 := by
    linarith
  have hgrowth : z.im ^ 2 * ‖f z‖ ≤ C * (1 + R * |z.im|) := by
    simpa only [hzR] using weighted_growth_on_real_axis hC hbound z
  calc
    ‖((R : ℂ) ^ 2 - z ^ 2) ^ 2 * f z‖ =
        (4 * R ^ 2) * (z.im ^ 2 * ‖f z‖) := by
      rw [norm_mul, norm_pow, norm_weight_sq_on_circle hzR]
      ring
    _ ≤ (4 * R ^ 2) * (C * (1 + R * |z.im|)) :=
      mul_le_mul_of_nonneg_left hgrowth (by positivity)
    _ = (4 * R ^ 2 * C) * (1 + R * |z.im|) := by ring
    _ ≤ (4 * R ^ 2 * C) * (2 * R ^ 2) :=
      mul_le_mul_of_nonneg_left hbracket (by positivity)
    _ = 8 * C * R ^ 4 := by ring

/-- A global bound obtained by cancelling the polynomial weight inside a
disc whose radius is larger than twice the norm of the evaluation point.
The constant `32` is deliberately not optimized. -/
theorem norm_le_of_weighted_im_growth {f : ℂ → ℂ} {C : ℝ}
    (hf : Differentiable ℂ f) (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, z.im ≠ 0 →
      z.im ^ 2 * ‖f z‖ ≤ C * (1 + ‖z‖ * |z.im|)) (w : ℂ) :
    ‖f w‖ ≤ 32 * C := by
  let R : ℝ := 2 * ‖w‖ + 1
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [norm_nonneg w]
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hR0 : 0 ≤ R := le_of_lt hRpos
  have hwR : ‖w‖ < R := by dsimp [R]; nlinarith [norm_nonneg w]
  have hw : w ∈ closure (ball (0 : ℂ) R) :=
    subset_closure (by simpa only [Metric.mem_ball, dist_zero_right] using hwR)
  have hmax := weighted_norm_le_on_closedBall hf hC hR hbound hw
  have hrev : R ^ 2 - ‖w‖ ^ 2 ≤ ‖(R : ℂ) ^ 2 - w ^ 2‖ := by
    have h := norm_sub_norm_le ((R : ℂ) ^ 2) (w ^ 2)
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0] at h
    exact h
  have hR2 : 2 * ‖w‖ ^ 2 ≤ R ^ 2 := by
    dsimp [R]
    nlinarith [norm_nonneg w, sq_nonneg ‖w‖]
  have hlower : R ^ 2 ≤ 2 * ‖(R : ℂ) ^ 2 - w ^ 2‖ := by
    linarith
  have hlower_sq : R ^ 4 ≤ 4 * ‖(R : ℂ) ^ 2 - w ^ 2‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (sq_nonneg R) hlower 2]
  have hmax' : ‖(R : ℂ) ^ 2 - w ^ 2‖ ^ 2 * ‖f w‖ ≤ 8 * C * R ^ 4 := by
    simpa only [norm_mul, norm_pow] using hmax
  have hcancel : R ^ 4 * ‖f w‖ ≤ R ^ 4 * (32 * C) := by
    calc
      R ^ 4 * ‖f w‖ ≤ (4 * ‖(R : ℂ) ^ 2 - w ^ 2‖ ^ 2) * ‖f w‖ :=
        mul_le_mul_of_nonneg_right hlower_sq (norm_nonneg _)
      _ = 4 * (‖(R : ℂ) ^ 2 - w ^ 2‖ ^ 2 * ‖f w‖) := by ring
      _ ≤ 4 * (8 * C * R ^ 4) := mul_le_mul_of_nonneg_left hmax' (by norm_num)
      _ = R ^ 4 * (32 * C) := by ring
  exact le_of_mul_le_mul_left hcancel (pow_pos hRpos 4)

/-- Entire functions with the weighted imaginary-part growth bound are constant. -/
theorem eq_at_zero_of_weighted_im_growth {f : ℂ → ℂ} {C : ℝ}
    (hf : Differentiable ℂ f) (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, z.im ≠ 0 →
      z.im ^ 2 * ‖f z‖ ≤ C * (1 + ‖z‖ * |z.im|)) (z : ℂ) :
    f z = f 0 := by
  apply hf.apply_eq_apply_of_bounded ?_
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨32 * C, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact norm_le_of_weighted_im_growth hf hC hbound w

/-- A limit of zero on the positive imaginary axis fixes the constant to zero. -/
theorem eq_zero_of_weighted_im_growth_of_tendsto {f : ℂ → ℂ} {C : ℝ}
    (hf : Differentiable ℂ f) (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, z.im ≠ 0 →
      z.im ^ 2 * ‖f z‖ ≤ C * (1 + ‖z‖ * |z.im|))
    (hlim : Tendsto (fun R : ℝ => f ((R : ℂ) * I)) atTop (𝓝 0)) :
    f = 0 := by
  have hconst : ∀ z : ℂ, f z = f 0 := eq_at_zero_of_weighted_im_growth hf hC hbound
  have hzero : f 0 = 0 := by
    have hlim' : Tendsto (fun _ : ℝ => f 0) atTop (𝓝 0) := by
      simpa only [hconst] using hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim'
  funext z
  simpa only [hzero, Pi.zero_apply] using hconst z

end ComplexAnalysis

end BrackenMelloy
