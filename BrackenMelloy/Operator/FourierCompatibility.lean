/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Compatibility of mathlib's unitary L² Fourier transform with the ordinary
Bochner integral on L¹ ∩ L². The proof uses the existing embedding into
tempered distributions and the fundamental lemma for smooth compact tests.
-/
module

public import BrackenMelloy.Operator.Multipliers

@[expose] public section

noncomputable section

namespace BrackenMelloy

open MeasureTheory SchwartzMap FourierTransform
open scoped ENNReal ContDiff

/-- On an integrable L² function the unitary Fourier transform is represented
by the ordinary Fourier integral, with mathlib's `exp (-2πixξ)` convention. -/
theorem fourierL2_coeFn_of_integrable (f : LogH) (hf : Integrable (f : ℝ → ℂ)) :
    (fourierL2 f : ℝ → ℂ) =ᵐ[volume] 𝓕 (f : ℝ → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (fourierL2 f)).locallyIntegrable (by norm_num))
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf).locallyIntegrable
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G : SchwartzMap ℝ ℂ := hgc'.toSchwartzMap hg'
  have h := congrArg (fun T : TemperedDistribution ℝ ℂ => T G)
    (Lp.fourier_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
  have hswap : (∫ x : ℝ, (𝓕 G : SchwartzMap ℝ ℂ) x * f x) =
      ∫ x : ℝ, G x * 𝓕 (f : ℝ → ℂ) x := by
    simpa only [SchwartzMap.fourier_coe, ContinuousLinearMap.mul_apply', flip_innerₗ] using!
      VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.mul ℂ ℂ) (μ := volume) (ν := volume) (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner G.integrable hf
  calc
    (∫ x : ℝ, g x • fourierL2 f x) =
        ∫ x : ℝ, G x * (𝓕 f : LogH) x := by rfl
    _ = ∫ x : ℝ, (𝓕 G : SchwartzMap ℝ ℂ) x * f x := by
      simpa only [smul_eq_mul] using h.symm
    _ = ∫ x : ℝ, G x * 𝓕 (f : ℝ → ℂ) x := hswap
    _ = ∫ x : ℝ, g x • 𝓕 (f : ℝ → ℂ) x := by rfl

/-- Function-level formulation of the L¹ ∩ L² compatibility theorem. -/
theorem fourierL2_toLp_coeFn {f : ℝ → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    (fourierL2 (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  have hcoe := hf2.coeFn_toLp
  exact (fourierL2_coeFn_of_integrable (hf2.toLp f) (hf.congr hcoe.symm)).trans
    (.of_forall fun x => Real.fourier_congr_ae hcoe x)

/-- Inverse version of the compatibility theorem. -/
theorem fourierL2_symm_coeFn_of_integrable (f : LogH) (hf : Integrable (f : ℝ → ℂ)) :
    (fourierL2.symm f : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ (f : ℝ → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (fourierL2.symm f)).locallyIntegrable (by norm_num))
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂.neg hf).locallyIntegrable
  intro g hg hgc
  have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G : SchwartzMap ℝ ℂ := hgc'.toSchwartzMap hg'
  have h := congrArg (fun T : TemperedDistribution ℝ ℂ => T G)
    (Lp.fourierInv_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at h
  have hswap : (∫ x : ℝ, (𝓕⁻ G : SchwartzMap ℝ ℂ) x * f x) =
      ∫ x : ℝ, G x * 𝓕⁻ (f : ℝ → ℂ) x := by
    have hflip : (-innerₗ ℝ).flip = -innerₗ ℝ := by
      ext
      simp
    simpa only [SchwartzMap.fourierInv_coe, ContinuousLinearMap.mul_apply',
      hflip] using!
      VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.mul ℂ ℂ) (μ := volume) (ν := volume) (L := -innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner.neg G.integrable hf
  calc
    (∫ x : ℝ, g x • fourierL2.symm f x) =
        ∫ x : ℝ, G x * (𝓕⁻ f : LogH) x := by rfl
    _ = ∫ x : ℝ, (𝓕⁻ G : SchwartzMap ℝ ℂ) x * f x := by
      simpa only [smul_eq_mul] using h.symm
    _ = ∫ x : ℝ, G x * 𝓕⁻ (f : ℝ → ℂ) x := hswap
    _ = ∫ x : ℝ, g x • 𝓕⁻ (f : ℝ → ℂ) x := by rfl

theorem fourierL2_symm_toLp_coeFn {f : ℝ → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    (fourierL2.symm (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  have hcoe := hf2.coeFn_toLp
  exact (fourierL2_symm_coeFn_of_integrable (hf2.toLp f) (hf.congr hcoe.symm)).trans
    (.of_forall fun x => Real.fourierInv_congr_ae hcoe x)

/-- A bounded Fourier multiplier on a Schwartz input is represented by the
ordinary inverse Fourier integral. No regularity of the multiplier is needed. -/
theorem fourierMultiplier_schwartz_coeFn (m : ℝ → ℂ) (hm : MemLp m ∞ volume)
    (g : SchwartzMap ℝ ℂ) :
    (fourierMultiplier m hm (g.toLp 2) : ℝ → ℂ) =ᵐ[volume]
      𝓕⁻ (fun t : ℝ => m t * 𝓕 (g : ℝ → ℂ) t) := by
  have hg : (fourierL2 (g.toLp 2) : ℝ → ℂ) =ᵐ[volume] 𝓕 (g : ℝ → ℂ) := by
    change (↑↑(𝓕 (g.toLp 2) : LogH)) =ᵐ[volume] _
    rw [SchwartzMap.toLp_fourier_eq]
    simpa only [SchwartzMap.fourier_coe] using (𝓕 g : SchwartzMap ℝ ℂ).coeFn_toLp
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume
  have hmf : (mulL2 m hm (fourierL2 (g.toLp 2)) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ => m t * 𝓕 (g : ℝ → ℂ) t := by
    filter_upwards [mulL2_coeFn m hm (fourierL2 (g.toLp 2)), hg] with t ht ht'
    rw [ht, ht']
  have hint : Integrable (fun t : ℝ => m t * 𝓕 (g : ℝ → ℂ) t) := by
    simpa only [SchwartzMap.fourier_coe, Pi.mul_apply] using!
      (𝓕 g : SchwartzMap ℝ ℂ).integrable.mul_of_top_right hm
  rw [fourierMultiplier_apply]
  exact (fourierL2_symm_coeFn_of_integrable _ (hint.congr hmf.symm)).trans
    (.of_forall fun x => Real.fourierInv_congr_ae hmf x)

end BrackenMelloy
