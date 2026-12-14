module

public import BrackenMelloy.Basic
public import BrackenMelloy.Kernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Locally uniform, square-integrable majorants for the entire kernel -/

@[expose] public section

noncomputable section

open Set MeasureTheory Metric

namespace BrackenMelloy

theorem norm_sin_sub_real_sq_le (z : ℂ) (q : ℝ) :
    ‖Complex.sin (z ^ 2 - (q : ℂ) ^ 2)‖ ≤
      ‖Complex.sin (z ^ 2)‖ + ‖Complex.cos (z ^ 2)‖ := by
  have hs : ‖Complex.sin ((q : ℂ) ^ 2)‖ ≤ 1 := by
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_sin,
      Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (q ^ 2)
  have hc : ‖Complex.cos ((q : ℂ) ^ 2)‖ ≤ 1 := by
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_cos,
      Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (q ^ 2)
  rw [Complex.sin_sub]
  calc
    _ ≤ ‖Complex.sin (z ^ 2) * Complex.cos ((q : ℂ) ^ 2)‖ +
        ‖Complex.cos (z ^ 2) * Complex.sin ((q : ℂ) ^ 2)‖ := norm_sub_le _ _
    _ ≤ ‖Complex.sin (z ^ 2)‖ * 1 + ‖Complex.cos (z ^ 2)‖ * 1 := by
      simp only [norm_mul]
      gcongr
    _ = _ := by ring

/-- On each closed complex disk the rows of the kernel admit a common `C/(1+q)`
majorant. This controls the integral at infinity as well as near the removable
diagonal singularity. -/
theorem kernelComplex_uniform_bound (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ q : ℝ, 0 < q →
      ‖kernelComplex z q‖ ≤ C / (1 + q) := by
  let T : ℝ := 2 * R + 1
  have hT : 0 ≤ T := by dsimp [T]; linarith
  have hcont : Continuous (fun x : ℂ × ℝ => ‖kernelComplex x.1 x.2‖) := by
    exact (continuous_kernelComplex.comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))).norm
  obtain ⟨C₀, hC₀⟩ :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_Icc : IsCompact (Icc 0 T))).bddAbove_image
      hcont.continuousOn
  have hcontN : Continuous (fun z : ℂ =>
      ‖Complex.sin (z ^ 2)‖ + ‖Complex.cos (z ^ 2)‖) := by fun_prop
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hcontN.continuousOn
  let D₀ := max C₀ 0
  let D₁ := max C₁ 0
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hD₁ : 0 ≤ D₁ := le_max_right _ _
  refine ⟨D₀ * (1 + T) + 2 * D₁ / Real.pi, by positivity, ?_⟩
  intro z hz q hq
  have hzball : z ∈ closedBall (0 : ℂ) R := by simpa using hz
  have hq1 : 0 < 1 + q := by linarith
  have hN : ‖Complex.sin (z ^ 2 - (q : ℂ) ^ 2)‖ ≤ D₁ :=
    (norm_sin_sub_real_sq_le z q).trans
      ((hC₁ (mem_image_of_mem _ hzball)).trans (le_max_left _ _))
  by_cases hqt : q ≤ T
  · have hK : ‖kernelComplex z q‖ ≤ D₀ :=
      (hC₀ (mem_image_of_mem _ (show (z, q) ∈ closedBall (0 : ℂ) R ×ˢ Icc 0 T from
        ⟨hzball, hq.le, hqt⟩))).trans (le_max_left C₀ 0)
    apply (le_div_iff₀ hq1).mpr
    calc
      ‖kernelComplex z q‖ * (1 + q) ≤ D₀ * (1 + T) := by gcongr
      _ ≤ D₀ * (1 + T) + 2 * D₁ / Real.pi := le_add_of_nonneg_right (by positivity)
  · have hqt' : 2 * R + 1 < q := by simpa [T] using lt_of_not_ge hqt
    have hden : (1 + q) / 2 ≤ ‖z - (q : ℂ)‖ := by
      have hh := norm_sub_norm_le (q : ℂ) z
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, norm_sub_rev] at hh
      linarith
    have hdenpos : 0 < ‖z - (q : ℂ)‖ := lt_of_lt_of_le (by positivity) hden
    have hneq : z ≠ (q : ℂ) := sub_ne_zero.mp (norm_pos_iff.mp hdenpos)
    rw [kernelComplex_eq_div hneq, norm_div, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    calc
      ‖Complex.sin (z ^ 2 - (q : ℂ) ^ 2)‖ / (Real.pi * ‖z - (q : ℂ)‖)
          ≤ D₁ / (Real.pi * ((1 + q) / 2)) := by gcongr
      _ = (2 * D₁ / Real.pi) / (1 + q) := by field_simp
      _ ≤ (D₀ * (1 + T) + 2 * D₁ / Real.pi) / (1 + q) :=
        div_le_div_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg hD₀ (by linarith))) hq1.le

theorem memLp_inv_one_add :
    MemLp (fun q : ℝ => (1 + q)⁻¹) 2 halfLineMeasure := by
  apply (memLp_two_iff_integrable_sq
    ((by fun_prop : Measurable (fun q : ℝ => (1 + q)⁻¹)).aestronglyMeasurable)).2
  have h := integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (m := 1) (c := 0)
    (by norm_num) (by norm_num)
  simpa [IntegrableOn, halfLineMeasure, Real.rpow_neg_ofNat, zpow_neg, inv_pow, add_comm] using h

theorem memLp_kernelComplex_row (z : ℂ) :
    MemLp (fun q : ℝ => kernelComplex z q) 2 halfLineMeasure := by
  obtain ⟨C, hC, hbound⟩ := kernelComplex_uniform_bound ‖z‖ (norm_nonneg z)
  have hc : Continuous (fun q : ℝ => kernelComplex z q) :=
    continuous_kernelComplex.comp (continuous_const.prodMk Complex.continuous_ofReal)
  apply (memLp_inv_one_add.const_mul C).mono' hc.aestronglyMeasurable
  filter_upwards [show ∀ᵐ q ∂halfLineMeasure, q ∈ Ioi (0 : ℝ) from
    ae_restrict_mem measurableSet_Ioi] with q hq
  simpa only [div_eq_mul_inv] using hbound z le_rfl q hq

theorem integrable_kernelComplex_mul (f : H) (z : ℂ) :
    Integrable (fun q : ℝ => kernelComplex z q * f q) halfLineMeasure := by
  exact (memLp_kernelComplex_row z).integrable_mul (Lp.memLp f)

/-- The pointwise integral continuation of the Bracken–Melloy kernel. -/
def entireKernelIntegral (f : H) (z : ℂ) : ℂ :=
  ∫ q : ℝ, kernelComplex z q * f q ∂halfLineMeasure

theorem entireKernelIntegral_add (f g : H) (z : ℂ) :
    entireKernelIntegral (f + g) z = entireKernelIntegral f z + entireKernelIntegral g z := by
  unfold entireKernelIntegral
  rw [← integral_add (integrable_kernelComplex_mul f z) (integrable_kernelComplex_mul g z)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with q hq
  simp only [hq, Pi.add_apply, mul_add]

theorem entireKernelIntegral_smul (c : ℂ) (f : H) (z : ℂ) :
    entireKernelIntegral (c • f) z = c * entireKernelIntegral f z := by
  unfold entireKernelIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with q hq
  simp only [hq, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end BrackenMelloy
