/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Identification of the bounded Fourier model on smooth compactly supported
test functions. The divided difference of the analytic phase cancels the
diagonal singularity before any integral is taken.
-/
module

public import BrackenMelloy.Operator.LogisticFourier
public import BrackenMelloy.Operator.FourierCompatibility
public import BrackenMelloy.Operator.KernelAlgebra
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

noncomputable section

namespace BrackenMelloy

open MeasureTheory Set SchwartzMap FourierTransform
open scoped ENNReal ContDiff

theorem analyticAt_phase (x : ℝ) : AnalyticAt ℝ phase x := by
  have harg : AnalyticAt ℝ (fun y : ℝ => (Real.exp (2 * y) : ℂ) * Complex.I) x := by
    apply AnalyticAt.mul
    · exact (Complex.ofRealCLM.analyticAt _).comp
        (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))
    · exact analyticAt_const
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp harg

theorem analyticAt_star_phase (x : ℝ) : AnalyticAt ℝ (fun y => star (phase y)) x :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (analyticAt_phase x)

@[fun_prop] theorem contDiff_phase : ContDiff ℝ ∞ phase := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (analyticAt_phase x).contDiffAt

@[fun_prop] theorem contDiff_star_phase : ContDiff ℝ ∞ (fun x => star (phase x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (analyticAt_star_phase x).contDiffAt

/-- Antisymmetric phase amplitude, translated so that its zero lies at zero. -/
def phaseDifference (x y : ℝ) : ℂ :=
  phase x * star (phase (y + x)) - star (phase x) * phase (y + x)

@[simp] theorem phaseDifference_zero (x : ℝ) : phaseDifference x 0 = 0 := by
  simp [phaseDifference, mul_comm]

theorem analyticAt_phaseDifference (x y : ℝ) : AnalyticAt ℝ (phaseDifference x) y := by
  have hshift : AnalyticAt ℝ (fun z : ℝ => z + x) y :=
    analyticAt_id.add analyticAt_const
  change AnalyticAt ℝ
    (fun z => phase x * star (phase (z + x)) - star (phase x) * phase (z + x)) y
  exact ((analyticAt_const.mul ((analyticAt_star_phase (y + x)).comp
    (f := fun z : ℝ => z + x) hshift)).sub
    (analyticAt_const.mul ((analyticAt_phase (y + x)).comp
      (f := fun z : ℝ => z + x) hshift)))

theorem contDiff_phaseDifference_dslope (x : ℝ) :
    ContDiff ℝ ∞ (dslope (phaseDifference x) 0) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  exact ((analyticAt_phaseDifference x y).dslope 0).contDiffAt

/-- The regular Schwartz quotient used for cancellation of the singularity. -/
def phaseDifferenceQuotient (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x : ℝ) : SchwartzMap ℝ ℂ := by
  have hsup : HasCompactSupport (fun y : ℝ => f (y + x)) :=
    hfc.comp_homeomorph (Homeomorph.addRight x)
  exact hsup.mul_left.toSchwartzMap
    ((contDiff_phaseDifference_dslope x).mul (hf.comp (contDiff_id.add contDiff_const)))

theorem phaseDifferenceQuotient_apply (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x y : ℝ) :
    phaseDifferenceQuotient f hf hfc x y = dslope (phaseDifference x) 0 y * f (y + x) := rfl

theorem coordinate_mul_phaseDifferenceQuotient (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x y : ℝ) :
    (y : ℂ) * phaseDifferenceQuotient f hf hfc x y = phaseDifference x y * f (y + x) := by
  rw [phaseDifferenceQuotient_apply, ← mul_assoc]
  congr 1
  simpa only [sub_zero, phaseDifference_zero, sub_zero] using!
    sub_smul_dslope (phaseDifference x) 0 y

/-- Translation of a compact smooth test function, bundled as a Schwartz map. -/
def translateTest (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x : ℝ) : SchwartzMap ℝ ℂ := by
  have hsup : HasCompactSupport (fun y : ℝ => f (y + x)) :=
    hfc.comp_homeomorph (Homeomorph.addRight x)
  exact hsup.toSchwartzMap (hf.comp (contDiff_id.add contDiff_const))

theorem translateTest_apply (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x y : ℝ) : translateTest f hf hfc x y = f (y + x) := rfl

def logisticFunctional (g : SchwartzMap ℝ ℂ) : ℂ :=
  ∫ t : ℝ, (aSymbol t : ℂ) * (𝓕 g : SchwartzMap ℝ ℂ) t

theorem logisticFunctional_sub (g h : SchwartzMap ℝ ℂ) :
    logisticFunctional (g - h) = logisticFunctional g - logisticFunctional h := by
  unfold logisticFunctional
  simp only [fourier_sub, sub_apply, mul_sub]
  exact integral_sub ((𝓕 g).integrable.mul_of_top_right memLp_aSymbol)
    ((𝓕 h).integrable.mul_of_top_right memLp_aSymbol)

theorem logisticFunctional_smul (c : ℂ) (g : SchwartzMap ℝ ℂ) :
    logisticFunctional (c • g) = c * logisticFunctional g := by
  unfold logisticFunctional
  simp only [fourier_smul, smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (aSymbol _ : ℂ) c]
  exact integral_const_mul _ _

theorem inverse_aSymbol_fourier_eq_translate (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x : ℝ) :
    𝓕⁻ (fun t : ℝ => (aSymbol t : ℂ) * 𝓕 f t) x =
      logisticFunctional (translateTest f hf hfc x) := by
  unfold logisticFunctional
  simp only [SchwartzMap.fourier_coe]
  have htrans : 𝓕 (fun y : ℝ => f (y + x)) =
      fun t : ℝ => Real.fourierChar (inner ℝ x t) • 𝓕 f t := by
    exact
      VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume (innerₗ ℝ) f x
  change 𝓕⁻ (fun t : ℝ => (aSymbol t : ℂ) * 𝓕 f t) x =
    ∫ t : ℝ, (aSymbol t : ℂ) * 𝓕 (fun y : ℝ => f (y + x)) t
  rw [htrans, Real.fourierInv_eq]
  congr 1
  ext t
  simp only [real_inner_comm t x, Circle.smul_def, smul_eq_mul]
  ring

def phaseMulTest (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : SchwartzMap ℝ ℂ :=
  (show HasCompactSupport (fun y => phase y * f y) from hfc.mul_left).toSchwartzMap
    (contDiff_phase.mul hf)

def starPhaseMulTest (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : SchwartzMap ℝ ℂ :=
  (show HasCompactSupport (fun y => star (phase y) * f y) from hfc.mul_left).toSchwartzMap
    (contDiff_star_phase.mul hf)

def phaseCombinationTest (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x : ℝ) : SchwartzMap ℝ ℂ :=
  phase x • translateTest (fun y => star (phase y) * f y)
      (contDiff_star_phase.mul hf) hfc.mul_left x -
    star (phase x) • translateTest (fun y => phase y * f y)
      (contDiff_phase.mul hf) hfc.mul_left x

theorem phaseCombinationTest_apply (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (x y : ℝ) :
    phaseCombinationTest f hf hfc x y = phaseDifference x y * f (y + x) := by
  change phase x * (star (phase (y + x)) * f (y + x)) -
    star (phase x) * (phase (y + x) * f (y + x)) = _
  unfold phaseDifference
  ring

theorem logisticFunctional_phaseCombination_eq_kernel (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (x : ℝ) :
    logisticFunctional (phaseCombinationTest f hf hfc x) =
      ∫ y : ℝ, logisticKernel y * (phaseDifference x y * f (y + x)) := by
  have heq : (fun y : ℝ => (y : ℂ) * phaseDifferenceQuotient f hf hfc x y) =
      (phaseCombinationTest f hf hfc x : ℝ → ℂ) := by
    ext y
    rw [coordinate_mul_phaseDifferenceQuotient, phaseCombinationTest_apply]
  have h := integral_aSymbol_fourier_mul_id_eq_kernel
    (phaseDifferenceQuotient f hf hfc x)
  rw [heq] at h
  simpa only [logisticFunctional, SchwartzMap.fourier_coe,
    coordinate_mul_phaseDifferenceQuotient] using h

theorem star_phaseOperator_coeFn (f : LogH) :
    (star phaseOperator f : ℝ → ℂ) =ᵐ[volume] fun x => star (phase x) * f x := by
  unfold phaseOperator
  rw [star_mulL2]
  exact mulL2_coeFn _ _ _

theorem phaseOperator_toLp_test (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    phaseOperator ((hfc.toSchwartzMap hf).toLp 2) = (phaseMulTest f hf hfc).toLp 2 := by
  apply Lp.ext
  filter_upwards [phaseOperator_coeFn ((hfc.toSchwartzMap hf).toLp 2),
    (hfc.toSchwartzMap hf).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
    (phaseMulTest f hf hfc).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume]
    with x hphase htest hmul
  rw [hphase, htest, hmul]
  rfl

theorem star_phaseOperator_toLp_test (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    star phaseOperator ((hfc.toSchwartzMap hf).toLp 2) = (starPhaseMulTest f hf hfc).toLp 2 := by
  apply Lp.ext
  filter_upwards [star_phaseOperator_coeFn ((hfc.toSchwartzMap hf).toLp 2),
    (hfc.toSchwartzMap hf).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
    (starPhaseMulTest f hf hfc).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume]
    with x hphase htest hmul
  rw [hphase, htest, hmul]
  rfl

/-- Dense-domain realization of the bounded model by an ordinary integral.
The apparent pole is canceled by `phaseDifference x 0 = 0`. -/
theorem logOperator_test_coeFn (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    (logOperator ((hfc.toSchwartzMap hf).toLp 2) : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y : ℝ, logisticKernel y * (phaseDifference x y * f (y + x)) := by
  rw [logOperator_eq_difference]
  change (↑↑(phaseOperator (aFourier (star phaseOperator ((hfc.toSchwartzMap hf).toLp 2))) -
      star phaseOperator (aFourier (phaseOperator ((hfc.toSchwartzMap hf).toLp 2))))) =ᵐ[volume] _
  rw [phaseOperator_toLp_test, star_phaseOperator_toLp_test]
  filter_upwards [Lp.coeFn_sub
      (phaseOperator (aFourier ((starPhaseMulTest f hf hfc).toLp 2)))
      (star phaseOperator (aFourier ((phaseMulTest f hf hfc).toLp 2))),
    phaseOperator_coeFn (aFourier ((starPhaseMulTest f hf hfc).toLp 2)),
    star_phaseOperator_coeFn (aFourier ((phaseMulTest f hf hfc).toLp 2)),
    fourierMultiplier_schwartz_coeFn (fun t => (aSymbol t : ℂ)) memLp_aSymbol
      (starPhaseMulTest f hf hfc),
    fourierMultiplier_schwartz_coeFn (fun t => (aSymbol t : ℂ)) memLp_aSymbol
      (phaseMulTest f hf hfc)] with x hsub hm hs hfm hfs
  rw [hsub, Pi.sub_apply, hm, hs]
  simp only [aFourier]
  rw [hfm, hfs]
  rw [← logisticFunctional_phaseCombination_eq_kernel f hf hfc x]
  unfold phaseCombinationTest
  rw [logisticFunctional_sub, logisticFunctional_smul, logisticFunctional_smul]
  congr 1 <;> congr 1
  · exact inverse_aSymbol_fourier_eq_translate (fun y => star (phase y) * f y)
      (contDiff_star_phase.mul hf) hfc.mul_left x
  · exact inverse_aSymbol_fourier_eq_translate (fun y => phase y * f y)
      (contDiff_phase.mul hf) hfc.mul_left x

/-- The dense-domain kernel identity in logarithmic coordinates, with the
Jacobian factors of the unitary change of variables made explicit. -/
theorem logOperator_test_kernel_coeFn (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    (logOperator ((hfc.toSchwartzMap hf).toLp 2) : ℝ → ℂ) =ᵐ[volume]
      fun x => (Real.exp (x / 2) : ℂ) *
        ∫ z : ℝ, (Real.exp (z / 2) : ℂ) * (kernel (Real.exp x) (Real.exp z) : ℂ) * f z := by
  refine (logOperator_test_coeFn f hf hfc).trans (.of_forall fun x => ?_)
  calc
    (∫ y : ℝ, logisticKernel y * (phaseDifference x y * f (y + x))) =
        ∫ y : ℝ, (Real.exp (x / 2) : ℂ) *
          ((Real.exp ((y + x) / 2) : ℂ) *
            (kernel (Real.exp x) (Real.exp (y + x)) : ℂ) * f (y + x)) := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0 : ℝ)] with y hy
      rw [← mul_assoc, phaseDifference, logisticKernel_phase_eq_kernel x y hy]
      ring
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_add_right_eq_self
        (fun z : ℝ => (Real.exp (z / 2) : ℂ) *
          (kernel (Real.exp x) (Real.exp z) : ℂ) * f z) x

end BrackenMelloy
