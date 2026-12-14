/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The actual half-line kernel formula for the bounded operator on the dense
domain obtained from smooth compactly supported logarithmic test functions.
-/
module

public import BrackenMelloy.Operator.KernelIdentification
public import BrackenMelloy.Operator.Definition
public import BrackenMelloy.Operator.KernelRealization

@[expose] public section

noncomputable section

namespace BrackenMelloy

open MeasureTheory Set SchwartzMap
open scoped ENNReal ContDiff

theorem entireKernelIntegral_symm_test (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (p : ℝ) :
    entireKernelIntegral (logCoordinates.symm ((hfc.toSchwartzMap hf).toLp 2)) (p : ℂ) =
      ∫ z : ℝ, (Real.exp (z / 2) : ℂ) * (kernel p (Real.exp z) : ℂ) * f z := by
  let g : LogH := (hfc.toSchwartzMap hf).toLp 2
  have hcoe := logCoordinates_coeFn (logCoordinates.symm g)
  rw [logCoordinates.apply_symm_apply] at hcoe
  have htest : (g : ℝ → ℂ) =ᵐ[volume] f :=
    (hfc.toSchwartzMap hf).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume
  change entireKernelIntegral (logCoordinates.symm g) (p : ℂ) = _
  calc
    entireKernelIntegral (logCoordinates.symm g) (p : ℂ) =
        ∫ z : ℝ, Real.exp z •
          (kernelComplex (p : ℂ) (Real.exp z) * logCoordinates.symm g (Real.exp z)) := by
      simpa only [entireKernelIntegral, halfLineMeasure] using!
        (integral_comp_exp (fun q : ℝ =>
          kernelComplex (p : ℂ) q * logCoordinates.symm g q)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hcoe, htest] with z hz htz
      rw [htz] at hz
      rw [kernelComplex_ofReal, hz]
      have he : (Real.exp z : ℂ) =
          (Real.exp (z / 2) : ℂ) * (Real.exp (z / 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      change (Real.exp z : ℂ) * _ = _
      rw [he]
      ring

/-- The kernel formula for the explicitly constructed operator on a dense
domain. All integrals are ordinary Bochner integrals. -/
theorem backflowOperator_test_kernel (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    (backflowOperator (logCoordinates.symm ((hfc.toSchwartzMap hf).toLp 2)) : ℝ → ℂ)
      =ᵐ[halfLineMeasure] fun p =>
        entireKernelIntegral (logCoordinates.symm ((hfc.toSchwartzMap hf).toLp 2)) (p : ℂ) := by
  let g : LogH := (hfc.toSchwartzMap hf).toLp 2
  have hlog := quasiMeasurePreserving_log.ae_eq_comp (logOperator_test_kernel_coeFn f hf hfc)
  have hback : backflowOperator (logCoordinates.symm g) = logCoordinates.symm (logOperator g) := by
    rw [backflowOperator_apply, logCoordinates.apply_symm_apply]
  change (backflowOperator (logCoordinates.symm g) : ℝ → ℂ) =ᵐ[halfLineMeasure] _
  rw [hback]
  filter_upwards [logCoordinates_symm_coeFn (logOperator g), hlog,
    ae_restrict_mem measurableSet_Ioi] with p hp hpl hpos
  dsimp only [Function.comp_apply] at hpl
  rw [hp, hpl]
  rw [Real.exp_log hpos, entireKernelIntegral_symm_test]
  have hc : (Real.exp (-Real.log p / 2) : ℂ) * (Real.exp (Real.log p / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -Real.log p / 2 + Real.log p / 2 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one]
  rw [← mul_assoc, hc, one_mul]

end BrackenMelloy
