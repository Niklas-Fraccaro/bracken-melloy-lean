module

public import BrackenMelloy.Localization.ShiftedSymbols

/-! # Explicit square-root Fourier multipliers -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexOrder

namespace BrackenMelloy

theorem fourierMultiplier_mul (m n : ℝ → ℂ)
    (hm : MemLp m ∞ volume) (hn : MemLp n ∞ volume) :
    fourierMultiplier (m * n) (hm.mul hn) =
      fourierMultiplier m hm * fourierMultiplier n hn := by
  simp only [fourierMultiplier, mulL2_mul m n hm hn, mul_assoc,
    ← mul_assoc fourierOperator (star fourierOperator),
    Unitary.mul_star_self_of_mem fourierOperator_mem_unitary, one_mul]

def aRootSymbol (t : ℝ) : ℝ := Real.sqrt (aSymbol t)

def bRootSymbol (t : ℝ) : ℝ := Real.sqrt (bSymbol t)

theorem aRootSymbol_nonneg (t : ℝ) : 0 ≤ aRootSymbol t := Real.sqrt_nonneg _

theorem bRootSymbol_nonneg (t : ℝ) : 0 ≤ bRootSymbol t := Real.sqrt_nonneg _

theorem aRootSymbol_le_one (t : ℝ) : aRootSymbol t ≤ 1 :=
  Real.sqrt_le_one.mpr (aSymbol_le_one t)

theorem bRootSymbol_le_one (t : ℝ) : bRootSymbol t ≤ 1 :=
  Real.sqrt_le_one.mpr (bSymbol_le_one t)

theorem memLp_aRootSymbol : MemLp (fun t ↦ (aRootSymbol t : ℂ)) ∞ volume := by
  apply memLp_top_of_bound
    ((Real.continuous_sqrt.comp continuous_aSymbol).ofReal.aestronglyMeasurable) 1
  exact .of_forall fun t ↦ by
    simpa [abs_of_nonneg (aRootSymbol_nonneg t)] using aRootSymbol_le_one t

theorem memLp_bRootSymbol : MemLp (fun t ↦ (bRootSymbol t : ℂ)) ∞ volume := by
  apply memLp_top_of_bound
    ((Real.continuous_sqrt.comp continuous_bSymbol).ofReal.aestronglyMeasurable) 1
  exact .of_forall fun t ↦ by
    simpa [abs_of_nonneg (bRootSymbol_nonneg t)] using bRootSymbol_le_one t

def aRootMultiplier : LogH →L[ℂ] LogH :=
  fourierMultiplier (fun t ↦ (aRootSymbol t : ℂ)) memLp_aRootSymbol

def bRootMultiplier : LogH →L[ℂ] LogH :=
  fourierMultiplier (fun t ↦ (bRootSymbol t : ℂ)) memLp_bRootSymbol

theorem aRootMultiplier_nonneg : 0 ≤ aRootMultiplier :=
  fourierMultiplier_nonneg _ _ (.of_forall fun t ↦ by exact_mod_cast aRootSymbol_nonneg t)

theorem bRootMultiplier_nonneg : 0 ≤ bRootMultiplier :=
  fourierMultiplier_nonneg _ _ (.of_forall fun t ↦ by exact_mod_cast bRootSymbol_nonneg t)

theorem aRootMultiplier_mul_self : aRootMultiplier * aRootMultiplier = aFourier := by
  rw [aRootMultiplier, ← fourierMultiplier_mul]
  apply fourierMultiplier_congr
  apply Filter.Eventually.of_forall
  intro t
  simpa only [Pi.mul_apply, ← Complex.ofReal_mul, aRootSymbol] using
    congrArg Complex.ofReal (Real.mul_self_sqrt (aSymbol_pos t).le)

theorem bRootMultiplier_mul_self : bRootMultiplier * bRootMultiplier = bFourier := by
  rw [bRootMultiplier, ← fourierMultiplier_mul]
  apply fourierMultiplier_congr
  apply Filter.Eventually.of_forall
  intro t
  simpa only [Pi.mul_apply, ← Complex.ofReal_mul, bRootSymbol] using
    congrArg Complex.ofReal (Real.mul_self_sqrt (bSymbol_nonneg t))

theorem norm_aRootMultiplier_le_one : ‖aRootMultiplier‖ ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ aRootMultiplier_nonneg).mpr
  exact fourierMultiplier_le_one _ _ (.of_forall fun t ↦ by exact_mod_cast aRootSymbol_le_one t)

theorem norm_bRootMultiplier_le_one : ‖bRootMultiplier‖ ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ bRootMultiplier_nonneg).mpr
  exact fourierMultiplier_le_one _ _ (.of_forall fun t ↦ by exact_mod_cast bRootSymbol_le_one t)

end BrackenMelloy
