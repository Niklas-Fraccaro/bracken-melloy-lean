module

public import BrackenMelloy.Operator.Translations
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Approximate eigenvectors for the logistic Fourier multiplier

A small frequency interval suffices. No smooth wavepacket scaling or
nonstationary-phase estimate is needed for this part of the proof.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology ENNReal

namespace BrackenMelloy

/-- The multiplier has normalized approximate eigenvectors at every value
of its continuous symbol. -/
theorem exists_aFourier_packet (ξ ε : ℝ) (hε : 0 < ε) :
    ∃ f : LogH, ‖f‖ = 1 ∧ ‖aFourier f - (aSymbol ξ : ℂ) • f‖ ≤ ε := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp continuous_aSymbol.continuousAt ε hε
  let s : Set ℝ := Ioo (ξ - δ) (ξ + δ)
  have hs : MeasurableSet s := measurableSet_Ioo
  have hfinite : volume s ≠ ∞ := measure_Ioo_lt_top.ne
  let k : LogH := indicatorConstLp 2 hs hfinite (1 : ℂ)
  have hkpos : 0 < ‖k‖ := by
    dsimp [k]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    apply Real.rpow_pos_of_pos
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hk : ‖k‖ ≠ 0 := hkpos.ne'
  have happrox : ‖mulL2 (fun t => (aSymbol t : ℂ)) memLp_aSymbol k - (aSymbol ξ : ℂ) • k‖ ≤
      ε * ‖k‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [mulL2_coeFn (fun t => (aSymbol t : ℂ)) memLp_aSymbol k,
      Lp.coeFn_smul (aSymbol ξ : ℂ) k,
      Lp.coeFn_sub (mulL2 (fun t => (aSymbol t : ℂ)) memLp_aSymbol k) ((aSymbol ξ : ℂ) • k),
      (show (k : ℝ → ℂ) =ᵐ[volume] s.indicator (fun _ => (1 : ℂ)) from indicatorConstLp_coeFn)]
      with t hm hsm hsub hkfun
    by_cases ht : t ∈ s
    · have hdist : dist t ξ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hh := (hcont hdist).le
      rw [Real.dist_eq] at hh
      simpa only [hsub, Pi.sub_apply, hm, hsm, Pi.smul_apply, smul_eq_mul, hkfun,
        indicator_of_mem ht, mul_one, norm_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] using hh
    · simp only [hsub, Pi.sub_apply, hm, hsm, Pi.smul_apply, smul_eq_mul, hkfun,
        indicator_of_notMem ht, mul_zero, sub_self, norm_zero, le_refl]
  let f : LogH := (‖k‖⁻¹ : ℂ) • fourierL2.symm k
  refine ⟨f, ?_, ?_⟩
  · dsimp [f]
    rw [norm_smul, fourierL2.symm.norm_map, norm_inv, Complex.norm_of_nonneg hkpos.le,
      inv_mul_cancel₀ hk]
  · have heq : aFourier f - (aSymbol ξ : ℂ) • f =
        (‖k‖⁻¹ : ℂ) • fourierL2.symm
          (mulL2 (fun t => (aSymbol t : ℂ)) memLp_aSymbol k - (aSymbol ξ : ℂ) • k) := by
      simp only [f, aFourier, fourierMultiplier_apply, map_smul, map_sub, smul_sub,
        smul_smul, mul_comm, fourierL2.apply_symm_apply]
    rw [heq, norm_smul, fourierL2.symm.norm_map,
      norm_inv, Complex.norm_of_nonneg hkpos.le]
    calc
      _ ≤ ‖k‖⁻¹ * (ε * ‖k‖) := mul_le_mul_of_nonneg_left happrox (inv_nonneg.mpr hkpos.le)
      _ = ε := by field_simp

/-- Translation preserves the error of the multiplier packet. -/
theorem aFourier_packet_translate (f : LogH) (ξ r : ℝ) :
    ‖aFourier (translateL2 r f) - (aSymbol ξ : ℂ) • translateL2 r f‖ =
      ‖aFourier f - (aSymbol ξ : ℂ) • f‖ := by
  rw [aFourier_translate, ← map_smul, ← map_sub, (translateL2 r).norm_map]

end BrackenMelloy
