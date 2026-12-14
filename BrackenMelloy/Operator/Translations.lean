module

public import BrackenMelloy.Operator.Multipliers
public import BrackenMelloy.Analysis.IntegralOperator

/-! # Translation of L² functions and bounded Fourier multipliers -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology ENNReal

namespace BrackenMelloy

/-- Translation to the right, `T_r f(x) = f(x-r)`, on actual L² classes. -/
def translateL2 (r : ℝ) : LogH →ₗᵢ[ℂ] LogH :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - r) (measurePreserving_sub_right volume r)

lemma translateL2_coeFn (r : ℝ) (f : LogH) :
    translateL2 r f =ᵐ[volume] fun x : ℝ => f (x - r) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume r)

lemma translateL2_schwartz (r : ℝ) (f : SchwartzMap ℝ ℂ) :
    translateL2 r (f.toLp 2) = (f.compSubConstCLM ℂ r).toLp 2 := by
  apply Lp.ext
  filter_upwards [translateL2_coeFn r (f.toLp 2),
    (measurePreserving_sub_right volume r).quasiMeasurePreserving.ae
      (f.coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0) volume),
    (f.compSubConstCLM ℂ r).coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0)] with x ht hf hs
  simp only [ht, hf, hs, SchwartzMap.compSubConstCLM_apply]

/-- The Fourier-side unit-modulus factor corresponding to translation. -/
def translationSymbol (r t : ℝ) : ℂ := Real.fourierChar (-r * t)

lemma norm_translationSymbol (r t : ℝ) : ‖translationSymbol r t‖ = 1 := by
  exact Circle.norm_coe _

lemma memLp_translationSymbol (r : ℝ) : MemLp (translationSymbol r) ∞ volume := by
  apply memLp_top_of_bound (by unfold translationSymbol; fun_prop) 1
  exact .of_forall fun t => (norm_translationSymbol r t).le

lemma fourier_translate_fun (r : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    𝓕 (fun x : ℝ => f (x - r)) t = translationSymbol r t * 𝓕 f t := by
  have h := congrFun
    (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume f (-r)) t
  simpa only [Real.fourier_real_eq, Fourier.fourierIntegral_def, Function.comp_def,
    sub_eq_add_neg, Circle.smul_def, smul_eq_mul, translationSymbol] using h

lemma fourierL2_schwartz (f : SchwartzMap ℝ ℂ) :
    fourierL2 (f.toLp 2) = (𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq f

/-- Fourier transform and translation agree with their usual formula on all
of L², proved from the dense Schwartz subspace. -/
theorem fourierL2_translate (r : ℝ) (f : LogH) :
    fourierL2 (translateL2 r f) =
      mulL2 (translationSymbol r) (memLp_translationSymbol r) (fourierL2 f) := by
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume)
    (p := 2) (by norm_num)).induction_on f ?_ ?_
  · apply isClosed_eq
    · exact fourierL2.continuous.comp (translateL2 r).continuous
    · exact (mulL2 _ _).continuous.comp fourierL2.continuous
  · intro φ
    change fourierL2 (translateL2 r (φ.toLp 2)) =
      mulL2 (translationSymbol r) (memLp_translationSymbol r) (fourierL2 (φ.toLp 2))
    rw [translateL2_schwartz, fourierL2_schwartz, fourierL2_schwartz]
    apply Lp.ext
    filter_upwards [(𝓕 (φ.compSubConstCLM ℂ r)).coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0),
      mulL2_coeFn (translationSymbol r) (memLp_translationSymbol r) ((𝓕 φ).toLp 2),
      (𝓕 φ).coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0)] with t hleft hright hφ
    rw [hleft, hright, hφ]
    exact fourier_translate_fun r φ t

/-- Every bounded Fourier multiplier commutes with spatial translation. -/
theorem fourierMultiplier_translate (m : ℝ → ℂ) (hm : MemLp m ∞ volume)
    (r : ℝ) (f : LogH) :
    fourierMultiplier m hm (translateL2 r f) = translateL2 r (fourierMultiplier m hm f) := by
  apply fourierL2.injective
  rw [fourierMultiplier_apply, fourierL2.apply_symm_apply, fourierL2_translate,
    fourierL2_translate, fourierMultiplier_apply, fourierL2.apply_symm_apply]
  have heq : mulL2 m hm * mulL2 (translationSymbol r) (memLp_translationSymbol r) =
      mulL2 (translationSymbol r) (memLp_translationSymbol r) * mulL2 m hm := by
    rw [← mulL2_mul, ← mulL2_mul]
    apply mulL2_congr
    exact .of_forall fun t => mul_comm _ _
  exact congrArg (fun T : LogH →L[ℂ] LogH => T (fourierL2 f)) heq

theorem aFourier_translate (r : ℝ) (f : LogH) :
    aFourier (translateL2 r f) = translateL2 r (aFourier f) :=
  fourierMultiplier_translate _ _ r f

end BrackenMelloy
