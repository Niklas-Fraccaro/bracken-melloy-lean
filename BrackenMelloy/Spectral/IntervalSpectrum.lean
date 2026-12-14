module

public import BrackenMelloy.Spectral.ApproximateSpectrum
public import BrackenMelloy.Spectral.MultiplierPackets
public import BrackenMelloy.Localization.TailWeight
public import BrackenMelloy.Operator.LogisticFourier

/-! # The reverse spectral inclusion from tail orthogonality

The mixed-operator bound from localization also proves the reverse inclusion.
This avoids the separate nonstationary-phase argument in §3.2 of the paper.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace BrackenMelloy

lemma logP_phase_apply (f : LogH) : logP (phaseOperator f) = phaseOperator (aFourier f) := by
  have h := congrArg (fun T : LogH →L[ℂ] LogH => T f)
    (Unitary.star_mul_self_of_mem phaseOperator_mem_unitary)
  change star phaseOperator (phaseOperator f) = f at h
  change phaseOperator (aFourier (star phaseOperator (phaseOperator f))) = _
  rw [h]

lemma norm_logP_phase_sub (f : LogH) (a : ℝ) :
    ‖logP (phaseOperator f) - (a : ℂ) • phaseOperator f‖ =
      ‖aFourier f - (a : ℂ) • f‖ := by
  rw [logP_phase_apply, ← map_smul, ← map_sub]
  exact phaseEquiv.norm_map _

/-- The only analytic input is the mixed-product estimate for the explicit
weight. All wavepacket and limiting steps are supplied by this theorem. -/
theorem aSymbol_sub_one_mem_spectrum_of_tail_cross_bound
    (hcross : ∀ α : ℝ, ∀ hα : 0 < α,
      ‖logQ * tailWeight α hα.le * logP‖ ≤ α / 2) (ξ : ℝ) :
    aSymbol ξ - 1 ∈ spectrum ℝ logOperator := by
  apply mem_real_spectrum_of_unit_approximate_eigenvectors
  intro ε hε
  let a := aSymbol ξ
  have ha : 0 < a := aSymbol_pos ξ
  have ha1 : a ≤ 1 := aSymbol_le_one ξ
  let α : ℝ := ε * a / 4
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨f, hf, hpacket⟩ := exists_aFourier_packet ξ (ε * a / 8) (by positivity)
  have hlim := tendsto_one_sub_tailWeight_translate_zero hα f
  obtain ⟨r, hr⟩ := (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).exists
  let u : LogH := phaseOperator (translateL2 r f)
  have hu : ‖u‖ = 1 := by
    change ‖phaseEquiv (translateL2 r f)‖ = 1
    rw [phaseEquiv.norm_map, (translateL2 r).norm_map, hf]
  have hP : ‖logP u - (a : ℂ) • u‖ ≤ ε * a / 8 := by
    rw [show u = phaseOperator (translateL2 r f) from rfl, norm_logP_phase_sub]
    exact (aFourier_packet_translate f ξ r).le.trans hpacket
  have hcut : ‖(1 - tailWeight α hα.le) u‖ ≤ ε / 4 := by
    rw [show u = phaseOperator (translateL2 r f) from rfl, norm_one_sub_tailWeight_phase]
    exact hr.le
  have hQ := second_contraction_bound logP logQ (tailWeight α hα.le)
    a (α / 2) (ε * a / 8) (ε / 4) u ha hu norm_logQ_le_one
      (norm_tailWeight_le_one hα.le) (hcross α hα) hP hcut
  have hQsmall : ‖logQ u‖ ≤ ε / 2 := by
    refine hQ.trans_eq ?_
    dsimp [α]
    field_simp
    ring
  refine ⟨u, hu, ?_⟩
  have hid : logOperator u - ((aSymbol ξ - 1 : ℝ) : ℂ) • u =
      (logP u - (a : ℂ) • u) + logQ u := by
    change (logP u + logQ u - u) - ((aSymbol ξ - 1 : ℝ) : ℂ) • u = _
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, a]
    abel
  rw [hid]
  calc
    _ ≤ ‖logP u - (a : ℂ) • u‖ + ‖logQ u‖ := norm_add_le _ _
    _ ≤ ε * a / 8 + ε / 2 := add_le_add hP hQsmall
    _ ≤ ε := by nlinarith

lemma range_aSymbol : Set.range aSymbol = Ioo (0 : ℝ) 1 := by
  ext a
  constructor
  · rintro ⟨ξ, rfl⟩
    rw [aSymbol_eq_sigmoid]
    rw [← Real.range_sigmoid]
    exact mem_range_self _
  · intro ha
    obtain ⟨x, hx⟩ := (show a ∈ Set.range Real.sigmoid from by rw [Real.range_sigmoid]; exact ha)
    refine ⟨x / (4 * Real.pi ^ 2), ?_⟩
    rw [aSymbol_eq_sigmoid]
    convert hx using 1
    congr 1
    field_simp

/-- The closed interval follows from approximate eigenvalues in its interior
and closedness of the ordinary spectrum. No Weyl criterion is required. -/
theorem interval_subset_spectrum_of_tail_cross_bound
    (hcross : ∀ α : ℝ, ∀ hα : 0 < α,
      ‖logQ * tailWeight α hα.le * logP‖ ≤ α / 2) :
    Icc (-1 : ℝ) 0 ⊆ spectrum ℝ logOperator := by
  have hinner : Ioo (-1 : ℝ) 0 ⊆ spectrum ℝ logOperator := by
    intro c hc
    have hca : c + 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
    rw [← range_aSymbol] at hca
    obtain ⟨ξ, hξ⟩ := hca
    have h := aSymbol_sub_one_mem_spectrum_of_tail_cross_bound hcross ξ
    simpa only [hξ, add_sub_cancel_right] using h
  rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
  exact (spectrum.isClosed ℝ logOperator).closure_subset_iff.mpr hinner

end BrackenMelloy
