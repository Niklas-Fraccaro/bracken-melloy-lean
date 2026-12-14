/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Connection with the paper's original domain C_c^∞(0,∞): its members are
represented by smooth functions on the real line whose compact support is
contained in the positive half-line.
-/
module

public import BrackenMelloy.Operator.TestKernelRealization

@[expose] public section

noncomputable section

namespace BrackenMelloy

open MeasureTheory Set SchwartzMap
open scoped ENNReal ContDiff

theorem contDiff_logPull_of_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (logPull f) := by
  unfold logPull
  exact (Complex.ofRealCLM.contDiff.comp (by fun_prop :
    ContDiff ℝ ∞ (fun x : ℝ => Real.exp (x / 2)))).mul (hf.comp (by fun_prop))

theorem hasCompactSupport_logPull {f : ℝ → ℂ} (hfc : HasCompactSupport f)
    (hpos : tsupport f ⊆ Ioi (0 : ℝ)) : HasCompactSupport (logPull f) := by
  have hlog : ContinuousOn Real.log (tsupport f) :=
    Real.continuousOn_log.mono fun p hp => (hpos hp).ne'
  apply HasCompactSupport.of_support_subset_isCompact (hfc.image_of_continuousOn hlog)
  intro x hx
  have hfx : f (Real.exp x) ≠ 0 := by
    intro hfzero
    exact hx (by simp [logPull, hfzero])
  exact ⟨Real.exp x, subset_tsupport f hfx, Real.log_exp x⟩

theorem memLp_positiveTest (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : MemLp f 2 halfLineMeasure :=
  MemLp.restrict _ (hf.continuous.memLp_of_hasCompactSupport hfc : MemLp f 2 volume)

/-- A compact smooth positive-half-line test function as an element of `H`. -/
def positiveTestToH (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : H :=
  (memLp_positiveTest f hf hfc).toLp f

theorem positiveTestToH_coeFn (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    (positiveTestToH f hf hfc : ℝ → ℂ) =ᵐ[halfLineMeasure] f :=
  (memLp_positiveTest f hf hfc).coeFn_toLp

theorem logCoordinates_positiveTest (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hpos : tsupport f ⊆ Ioi (0 : ℝ)) :
    logCoordinates (positiveTestToH f hf hfc) =
      ((hasCompactSupport_logPull hfc hpos).toSchwartzMap
        (contDiff_logPull_of_contDiff hf)).toLp 2 := by
  apply Lp.ext
  filter_upwards [logCoordinates_coeFn (positiveTestToH f hf hfc),
    quasiMeasurePreserving_exp.ae_eq_comp (positiveTestToH_coeFn f hf hfc),
    ((hasCompactSupport_logPull hfc hpos).toSchwartzMap
      (contDiff_logPull_of_contDiff hf)).coeFn_toLp
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume] with x hx hfcx htx
  dsimp only [Function.comp_apply] at hfcx
  rw [hx, hfcx, htx]
  rfl

/-- The explicit bounded operator extends the original integral formula on
the paper's smooth compact positive test domain. -/
theorem backflowOperator_positiveTest_kernel (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hpos : tsupport f ⊆ Ioi (0 : ℝ)) :
    (backflowOperator (positiveTestToH f hf hfc) : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p => entireKernelIntegral (positiveTestToH f hf hfc) (p : ℂ) := by
  have hH : logCoordinates.symm (((hasCompactSupport_logPull hfc hpos).toSchwartzMap
      (contDiff_logPull_of_contDiff hf)).toLp 2) = positiveTestToH f hf hfc := by
    apply logCoordinates.injective
    rw [logCoordinates.apply_symm_apply, logCoordinates_positiveTest f hf hfc hpos]
  have h := backflowOperator_test_kernel (logPull f)
    (contDiff_logPull_of_contDiff hf) (hasCompactSupport_logPull hfc hpos)
  simpa only [hH] using h

theorem backflowOperator_positiveTest_integral (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hpos : tsupport f ⊆ Ioi (0 : ℝ)) :
    (backflowOperator (positiveTestToH f hf hfc) : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p => ∫ q : ℝ in Ioi 0, (kernel p q : ℂ) * f q := by
  refine (backflowOperator_positiveTest_kernel f hf hfc hpos).trans (.of_forall fun p => ?_)
  unfold entireKernelIntegral
  change (∫ q : ℝ, kernelComplex (p : ℂ) q * positiveTestToH f hf hfc q ∂halfLineMeasure) =
    ∫ q : ℝ, (kernel p q : ℂ) * f q ∂halfLineMeasure
  apply integral_congr_ae
  filter_upwards [positiveTestToH_coeFn f hf hfc] with q hq
  rw [kernelComplex_ofReal, hq]

/-- The literal sine-kernel formula on `C_c^∞(0,∞)`. The diagonal is a null
singleton, so its value is immaterial for this integral formula. -/
theorem backflowOperator_positiveTest_sine_integral (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hpos : tsupport f ⊆ Ioi (0 : ℝ)) :
    (backflowOperator (positiveTestToH f hf hfc) : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p => ∫ q : ℝ in Ioi 0,
        ((-Real.sin (p ^ 2 - q ^ 2) / (Real.pi * (p - q)) : ℝ) : ℂ) * f q := by
  refine (backflowOperator_positiveTest_integral f hf hfc hpos).trans (.of_forall fun p => ?_)
  apply integral_congr_ae
  filter_upwards [(volume.restrict (Ioi (0 : ℝ))).ae_ne p] with q hpq
  rw [kernel_eq_div hpq.symm]

end BrackenMelloy
