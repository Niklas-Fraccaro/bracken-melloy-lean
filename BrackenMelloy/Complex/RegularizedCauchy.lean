module

public import BrackenMelloy.KernelBounds
public import BrackenMelloy.Complex.EntireIntegral
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Regularization of half-line Cauchy transforms

The two summands in `regularizedCauchyIntegrand` must be integrated together.
Their cancellation at infinity produces an integrable function, even though
the individual summands need not be integrable on the half-line.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology MeasureTheory

namespace BrackenMelloy

namespace ComplexAnalysis

/-- Divided differences are symmetric, including the removable diagonal. -/
lemma dslope_swap (h : ℂ → ℂ) (a b : ℂ) : dslope h a b = dslope h b a := by
  by_cases hab : a = b
  · subst b
    rfl
  · rw [dslope_of_ne _ (Ne.symm hab), dslope_of_ne _ hab, slope_comm]

/-- An entire function with a bounded derivative has bounded divided
differences when both arguments belong to the same closed disc. -/
lemma norm_dslope_le_on_closedBall {h : ℂ → ℂ} {T D : ℝ}
    (hh : Differentiable ℂ h)
    (hD : ∀ z : ℂ, ‖z‖ ≤ T → ‖deriv h z‖ ≤ D)
    {a b : ℂ} (ha : ‖a‖ ≤ T) (hb : ‖b‖ ≤ T) :
    ‖dslope h a b‖ ≤ D := by
  by_cases hab : b = a
  · subst b
    rw [dslope_same]
    exact hD a ha
  · have hmean : ‖h b - h a‖ ≤ D * ‖b - a‖ := by
      apply Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall (0 : ℂ) T)
        (fun z _ => hh z) (fun z hz => hD z (by simpa using hz))
        (convex_closedBall (0 : ℂ) T) (by simpa using ha) (by simpa using hb)
    have hid := congrArg norm (sub_smul_dslope h a b)
    rw [norm_smul] at hid
    have hn : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
    have : ‖b - a‖ * ‖dslope h a b‖ ≤ ‖b - a‖ * D := by
      rw [hid]
      simpa only [mul_comm] using hmean
    exact le_of_mul_le_mul_left this hn

/-- The diagonal singularity is filled using `dslope`. -/
def regularizedCauchyIntegrand (h : ℂ → ℂ) (z : ℂ) (q : ℝ) : ℂ :=
  dslope h (q : ℂ) z + h z / (1 + (q : ℂ))

/-- The ordinary half-line Cauchy transform. Its meaningful domain is the
complement of the nonnegative real axis. -/
def cauchyTransform (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∫ q : ℝ, h (q : ℂ) / ((q : ℂ) - z) ∂halfLineMeasure

/-- The globally regularized transform, obtained by integrating the combined
integrand rather than its generally nonintegrable summands. -/
def regularizedCauchy (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * ∫ q : ℝ, regularizedCauchyIntegrand h z q ∂halfLineMeasure

theorem differentiable_regularizedCauchyIntegrand {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (q : ℝ) :
    Differentiable ℂ (fun z => regularizedCauchyIntegrand h z q) := by
  have hd : Differentiable ℂ (dslope h (q : ℂ)) :=
    fun z => ((hh.analyticAt z).dslope (q : ℂ)).differentiableAt
  exact hd.add (hh.div_const (1 + (q : ℂ)))

theorem aestronglyMeasurable_regularizedCauchyIntegrand {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (z : ℂ) :
    AEStronglyMeasurable (regularizedCauchyIntegrand h z) halfLineMeasure := by
  have hd : Continuous (dslope h z) :=
    (show Differentiable ℂ (dslope h z) from
      fun w => ((hh.analyticAt w).dslope z).differentiableAt).continuous
  have hc : Continuous (fun q : ℝ => dslope h (q : ℂ) z) := by
    simpa only [dslope_swap h _ z, Function.comp_def] using hd.comp Complex.continuous_ofReal
  have hm : Measurable (fun q : ℝ => h z / (1 + (q : ℂ))) := by fun_prop
  exact hc.aestronglyMeasurable.add hm.aestronglyMeasurable

/-- The convergent rational decomposition used for tail estimates. -/
theorem regularizedCauchyIntegrand_eq {h : ℂ → ℂ} {z : ℂ} {q : ℝ}
    (hzq : z ≠ (q : ℂ)) (hq : 0 < q) :
    regularizedCauchyIntegrand h z q =
      h (q : ℂ) / ((q : ℂ) - z) -
        ((1 + z) * h z) / ((1 + (q : ℂ)) * ((q : ℂ) - z)) := by
  have hq1 : (1 + (q : ℂ)) ≠ 0 := by
    have : (1 + q : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  rw [regularizedCauchyIntegrand, dslope_of_ne _ hzq, slope_comm]
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  field_simp [sub_ne_zero.mpr hzq.symm, hq1]
  ring

/-- On each closed disc, the regularized integrand has an explicit common
majorant consisting of an `L² × L²` term and an integrable square-decay term. -/
theorem regularizedCauchyIntegrand_uniform_bound {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (R : ℝ) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ R → ∀ q : ℝ, 0 < q →
      ‖regularizedCauchyIntegrand h z q‖ ≤
        2 * ‖h (q : ℂ)‖ / (1 + q) + D / (1 + q) ^ 2 := by
  let T : ℝ := 2 * R + 1
  have hRT : R ≤ T := by dsimp [T]; linarith
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) T).exists_bound_of_continuousOn
    hh.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) T).exists_bound_of_continuousOn
    hh.deriv.continuous.continuousOn
  let D₀ : ℝ := max C₀ 0
  let D₁ : ℝ := max C₁ 0
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hD₁ : 0 ≤ D₁ := le_max_right _ _
  have hval : ∀ z : ℂ, ‖z‖ ≤ T → ‖h z‖ ≤ D₀ := by
    intro z hz
    exact (hC₀ z (by simpa using hz)).trans (le_max_left _ _)
  have hderiv : ∀ z : ℂ, ‖z‖ ≤ T → ‖deriv h z‖ ≤ D₁ := by
    intro z hz
    exact (hC₁ z (by simpa using hz)).trans (le_max_left _ _)
  let D : ℝ := (D₁ + D₀) * (1 + T) ^ 2 + 2 * (1 + R) * D₀
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro z hz q hq
  have hzT : ‖z‖ ≤ T := hz.trans hRT
  have hq1 : 0 < 1 + q := by linarith
  have hden : ‖1 + (q : ℂ)‖ = 1 + q := by
    norm_cast
    exact abs_of_pos hq1
  by_cases hqt : q ≤ T
  · have hqT : ‖(q : ℂ)‖ ≤ T := by
      simpa only [Complex.norm_of_nonneg hq.le] using hqt
    have hds := norm_dslope_le_on_closedBall hh hderiv hqT hzT
    have hterm : ‖h z / (1 + (q : ℂ))‖ ≤ D₀ := by
      rw [norm_div, hden]
      apply (div_le_iff₀ hq1).mpr
      calc
        ‖h z‖ ≤ D₀ := hval z hzT
        _ ≤ D₀ * (1 + q) := by nlinarith
    have hsmall : ‖regularizedCauchyIntegrand h z q‖ ≤ D₁ + D₀ :=
      (norm_add_le _ _).trans (add_le_add hds hterm)
    have hsq : (1 + q) ^ 2 ≤ (1 + T) ^ 2 :=
      pow_le_pow_left₀ hq1.le (by linarith) 2
    have hmajor : D₁ + D₀ ≤ D / (1 + q) ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hq1)).mpr
      calc
        (D₁ + D₀) * (1 + q) ^ 2 ≤ (D₁ + D₀) * (1 + T) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ D := le_add_of_nonneg_right (by positivity)
    exact hsmall.trans (hmajor.trans (le_add_of_nonneg_left (by positivity)))
  · have hqT : T < q := lt_of_not_ge hqt
    have hzq : z ≠ (q : ℂ) := by
      intro heq
      have : ‖z‖ = q := by rw [heq, Complex.norm_of_nonneg hq.le]
      dsimp [T] at hqT
      linarith
    have hdist : (1 + q) / 2 ≤ ‖(q : ℂ) - z‖ := by
      have hn := norm_sub_norm_le (q : ℂ) z
      rw [Complex.norm_of_nonneg hq.le] at hn
      dsimp [T] at hqT
      linarith
    have hterm₁ : ‖h (q : ℂ) / ((q : ℂ) - z)‖ ≤
        2 * ‖h (q : ℂ)‖ / (1 + q) := by
      rw [norm_div]
      calc
        ‖h (q : ℂ)‖ / ‖(q : ℂ) - z‖ ≤ ‖h (q : ℂ)‖ / ((1 + q) / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hdist
        _ = 2 * ‖h (q : ℂ)‖ / (1 + q) := by field_simp
    have hnadd : ‖1 + z‖ ≤ 1 + R := by
      calc
        ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
        _ ≤ 1 + R := by rw [norm_one]; linarith
    have hterm₂ : ‖((1 + z) * h z) / ((1 + (q : ℂ)) * ((q : ℂ) - z))‖ ≤
        D / (1 + q) ^ 2 := by
      rw [norm_div, norm_mul, norm_mul, hden]
      calc
        (‖1 + z‖ * ‖h z‖) / ((1 + q) * ‖(q : ℂ) - z‖) ≤
            ((1 + R) * D₀) / ((1 + q) * ((1 + q) / 2)) := by
          gcongr
          exact hval z hzT
        _ = (2 * (1 + R) * D₀) / (1 + q) ^ 2 := by field_simp
        _ ≤ D / (1 + q) ^ 2 :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
    rw [regularizedCauchyIntegrand_eq hzq hq]
    exact (norm_sub_le _ _).trans (add_le_add hterm₁ hterm₂)

theorem integrable_regularizedCauchy_majorant {h : ℂ → ℂ}
    (hLp : MemLp (fun q : ℝ => h (q : ℂ)) 2 halfLineMeasure) (D : ℝ) :
    Integrable (fun q : ℝ =>
      2 * ‖h (q : ℂ)‖ / (1 + q) + D / (1 + q) ^ 2) halfLineMeasure := by
  have h₁ : Integrable (fun q : ℝ => 2 * ‖h (q : ℂ)‖ / (1 + q)) halfLineMeasure := by
    simpa only [Pi.mul_apply, div_eq_mul_inv, mul_assoc] using
      (hLp.norm.integrable_mul memLp_inv_one_add).const_mul 2
  have h₂ : Integrable (fun q : ℝ => D / (1 + q) ^ 2) halfLineMeasure := by
    simp_rw [div_eq_mul_inv, ← inv_pow]
    simpa only [Pi.mul_apply, pow_two] using
      (memLp_inv_one_add.integrable_mul memLp_inv_one_add).const_mul D
  exact h₁.add h₂

/-- The regularized Cauchy transform is entire for every entire density whose
restriction to the positive half-line belongs to `L²`. -/
theorem differentiable_regularizedCauchy {h : ℂ → ℂ}
    (hh : Differentiable ℂ h)
    (hLp : MemLp (fun q : ℝ => h (q : ℂ)) 2 halfLineMeasure) :
    Differentiable ℂ (regularizedCauchy h) := by
  apply Differentiable.const_mul _ ((2 * Real.pi * I)⁻¹)
  apply differentiable_integral_of_entire_of_locally_dominated
    (fun q => differentiable_regularizedCauchyIntegrand hh q)
    (fun z => aestronglyMeasurable_regularizedCauchyIntegrand hh z)
  intro R hR
  obtain ⟨D, hD, hbound⟩ := regularizedCauchyIntegrand_uniform_bound hh R hR
  refine ⟨fun q => 2 * ‖h (q : ℂ)‖ / (1 + q) + D / (1 + q) ^ 2,
    integrable_regularizedCauchy_majorant hLp D, ?_⟩
  filter_upwards [show ∀ᵐ q ∂halfLineMeasure, q ∈ Ioi (0 : ℝ) from
    ae_restrict_mem measurableSet_Ioi] with q hq
  exact fun z hz => hbound z hz q hq

/-- Translation to the right preserves the slit plane. -/
lemma real_sub_mem_slitPlane {z : ℂ} (hz : -z ∈ slitPlane)
    {q : ℝ} (hq : 0 ≤ q) : (q : ℂ) - z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  simp only [neg_re, neg_im, neg_ne_zero] at hz
  rcases hz with hz | hz
  · left
    simp only [sub_re, ofReal_re]
    linarith
  · right
    simpa using hz

/-- The distance from a point outside the positive half-line to that
half-line has a strictly positive lower bound. -/
lemma exists_pos_le_norm_real_sub {z : ℂ} (hz : -z ∈ slitPlane) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 0 ≤ q → δ ≤ ‖(q : ℂ) - z‖ := by
  rw [mem_slitPlane_iff] at hz
  simp only [neg_re, neg_im, neg_ne_zero] at hz
  rcases hz with hz | hz
  · refine ⟨-z.re, hz, ?_⟩
    intro q hq
    have := re_le_norm ((q : ℂ) - z)
    simp only [sub_re, ofReal_re] at this
    linarith
  · refine ⟨|z.im|, abs_pos.mpr hz, ?_⟩
    intro q _
    simpa using abs_im_le_norm ((q : ℂ) - z)

/-- Off the slit, the Cauchy kernel is bounded by an integrable-square
multiple of `(1 + q)⁻¹`. -/
lemma cauchyKernel_bound {z : ℂ} (hz : -z ∈ slitPlane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q →
      ‖((q : ℂ) - z)⁻¹‖ ≤ C / (1 + q) := by
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_le_norm_real_sub hz
  let T : ℝ := 2 * ‖z‖ + 1
  let C : ℝ := (1 + T) / δ + 2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro q hq
  have hq1 : 0 < 1 + q := by linarith
  have hn : 0 < ‖(q : ℂ) - z‖ := lt_of_lt_of_le hδ (hdist q hq.le)
  rw [norm_inv, ← one_div]
  by_cases hqT : q ≤ T
  · have h₁ := one_div_le_one_div_of_le hδ (hdist q hq.le)
    apply h₁.trans
    apply (le_div_iff₀ hq1).mpr
    dsimp [C]
    have : (1 + q) / δ ≤ (1 + T) / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ.le
    simpa only [one_div, inv_mul_eq_div] using this.trans (le_add_of_nonneg_right (by norm_num))
  · have hnormq : ‖(q : ℂ)‖ = q := by simp [abs_of_pos hq]
    have htriangle := norm_le_norm_sub_add (q : ℂ) z
    rw [hnormq] at htriangle
    have hden : (1 + q) / 2 ≤ ‖(q : ℂ) - z‖ := by
      dsimp [T] at hqT
      linarith
    have h₁ := one_div_le_one_div_of_le (half_pos hq1) hden
    calc
      1 / ‖(q : ℂ) - z‖ ≤ 1 / ((1 + q) / 2) := h₁
      _ = 2 / (1 + q) := by field_simp
      _ ≤ C / (1 + q) := by
        apply div_le_div_of_nonneg_right _ hq1.le
        dsimp [C]
        exact le_add_of_nonneg_left (div_nonneg (by positivity) hδ.le)

theorem memLp_cauchyKernel {z : ℂ} (hz : -z ∈ slitPlane) :
    MemLp (fun q : ℝ => ((q : ℂ) - z)⁻¹) 2 halfLineMeasure := by
  obtain ⟨C, _, hC⟩ := cauchyKernel_bound hz
  apply (memLp_inv_one_add.const_mul C).mono' (by fun_prop)
  filter_upwards [show ∀ᵐ q ∂halfLineMeasure, q ∈ Ioi (0 : ℝ) from
    ae_restrict_mem measurableSet_Ioi] with q hq
  simpa only [div_eq_mul_inv] using hC q hq

theorem integrable_cauchyTransform_integrand {h : ℂ → ℂ} {z : ℂ}
    (hz : -z ∈ slitPlane)
    (hLp : MemLp (fun q : ℝ => h (q : ℂ)) 2 halfLineMeasure) :
    Integrable (fun q : ℝ => h (q : ℂ) / ((q : ℂ) - z)) halfLineMeasure := by
  have hprod := hLp.integrable_mul (memLp_cauchyKernel hz)
  convert hprod using 1
  ext q
  exact div_eq_mul_inv _ _

/-- The subtraction which regularizes the Cauchy kernel is integrable. -/
theorem integrable_cauchyKernel_sub {z : ℂ} (hz : -z ∈ slitPlane) :
    Integrable (fun q : ℝ =>
      ((q : ℂ) - z)⁻¹ - (1 + (q : ℂ))⁻¹) halfLineMeasure := by
  have hbase : MemLp (fun q : ℝ => (1 + (q : ℂ))⁻¹) 2 halfLineMeasure := by
    simpa [sub_neg_eq_add, add_comm] using
      (memLp_cauchyKernel (z := -1) (by simp))
  have hprod := ((memLp_cauchyKernel hz).integrable_mul hbase).const_mul (1 + z)
  apply hprod.congr
  filter_upwards [show ∀ᵐ q ∂halfLineMeasure, q ∈ Ioi (0 : ℝ) from
    ae_restrict_mem measurableSet_Ioi] with q hq
  have hqz : (q : ℂ) - z ≠ 0 := slitPlane_ne_zero (real_sub_mem_slitPlane hz hq.le)
  have hq1 : 1 + (q : ℂ) ≠ 0 := by
    have : 0 < 1 + q := by exact add_pos zero_lt_one hq
    exact_mod_cast this.ne'
  change (1 + z) * (((q : ℂ) - z)⁻¹ * (1 + (q : ℂ))⁻¹) = _
  field_simp
  ring

lemma hasDerivAt_cauchyKernel_log_primitive {z : ℂ} (hz : -z ∈ slitPlane)
    {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (fun t : ℝ =>
      log ((t : ℂ) - z) - log (1 + (t : ℂ)))
      (((q : ℂ) - z)⁻¹ - (1 + (q : ℂ))⁻¹) q := by
  have h₁ := (((hasDerivAt_id (q : ℂ)).sub_const z).clog
    (real_sub_mem_slitPlane hz hq)).comp_ofReal
  have hq1 : 1 + (q : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    simp only [add_re, one_re, ofReal_re]
    linarith
  have h₂ := (((hasDerivAt_id (q : ℂ)).const_add 1).clog hq1).comp_ofReal
  simpa only [one_div, id_eq] using h₁.fun_sub h₂

lemma cauchyKernel_log_primitive_eq {z : ℂ} (hz : -z ∈ slitPlane)
    {q : ℝ} (hq : 0 ≤ q) :
    log ((q : ℂ) - z) - log (1 + (q : ℂ)) =
      log (((q : ℂ) - z) / (1 + (q : ℂ))) := by
  have hpos : 0 < 1 + q := by linarith
  have hq1 : 1 + (q : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hqz := slitPlane_ne_zero (real_sub_mem_slitPlane hz hq)
  have hlog := log_mul_ofReal (1 + q) hpos
    (((q : ℂ) - z) / (1 + (q : ℂ))) (div_ne_zero hqz hq1)
  rw [ofReal_log hpos.le] at hlog
  simp only [ofReal_add, ofReal_one, div_mul_cancel₀ _ hq1] at hlog
  linear_combination hlog

lemma tendsto_cauchyKernel_log_primitive {z : ℂ} (hz : -z ∈ slitPlane) :
    Tendsto (fun q : ℝ => log ((q : ℂ) - z) - log (1 + (q : ℂ)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun q : ℝ => 1 + q) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_id
  have hi : Tendsto (fun q : ℝ => (1 + (q : ℂ))⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_add, ofReal_one, ofReal_zero] using
      (tendsto_inv_atTop_zero.comp ht).ofReal
  have harg : Tendsto (fun q : ℝ => 1 - (1 + z) * (1 + (q : ℂ))⁻¹)
      atTop (𝓝 (1 : ℂ)) := by
    simpa only [mul_zero, sub_zero] using (hi.const_mul (1 + z)).const_sub 1
  have hlog : Tendsto
      (fun q : ℝ => log (1 - (1 + z) * (1 + (q : ℂ))⁻¹)) atTop (𝓝 0) := by
    simpa only [log_one] using harg.clog one_mem_slitPlane
  apply hlog.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
  rw [cauchyKernel_log_primitive_eq hz hq]
  congr 1
  have hq1 : 1 + (q : ℂ) ≠ 0 := by
    have : 0 < 1 + q := by linarith
    exact_mod_cast this.ne'
  field_simp
  ring

/-- The exact logarithmic correction on the complement of the positive
half-line. No limiting boundary values are used. -/
theorem integral_cauchyKernel_sub {z : ℂ} (hz : -z ∈ slitPlane) :
    (∫ q : ℝ, ((q : ℂ) - z)⁻¹ - (1 + (q : ℂ))⁻¹ ∂halfLineMeasure) =
      -log (-z) := by
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (0 : ℝ)) (m := (0 : ℂ))
    (fun q hq => hasDerivAt_cauchyKernel_log_primitive hz hq)
    (integrable_cauchyKernel_sub hz) (tendsto_cauchyKernel_log_primitive hz)
  simpa only [ofReal_zero, zero_sub, add_zero, log_one, sub_zero,
    halfLineMeasure] using hFTC

theorem integrable_regularizedCauchyIntegrand {h : ℂ → ℂ}
    (hh : Differentiable ℂ h)
    (hLp : MemLp (fun q : ℝ => h (q : ℂ)) 2 halfLineMeasure) (z : ℂ) :
    Integrable (regularizedCauchyIntegrand h z) halfLineMeasure := by
  obtain ⟨D, _, hD⟩ := regularizedCauchyIntegrand_uniform_bound hh ‖z‖ (norm_nonneg z)
  apply (integrable_regularizedCauchy_majorant hLp D).mono'
    (aestronglyMeasurable_regularizedCauchyIntegrand hh z)
  filter_upwards [show ∀ᵐ q ∂halfLineMeasure, q ∈ Ioi (0 : ℝ) from
    ae_restrict_mem measurableSet_Ioi] with q hq
  exact hD z le_rfl q hq

/-- The entire regularization and the ordinary Cauchy transform differ by
an explicit principal logarithm. -/
theorem regularizedCauchy_eq_cauchyTransform_add_log {h : ℂ → ℂ} {z : ℂ}
    (hLp : MemLp (fun q : ℝ => h (q : ℂ)) 2 halfLineMeasure)
    (hz : -z ∈ slitPlane) :
    regularizedCauchy h z = cauchyTransform h z +
      (2 * Real.pi * I)⁻¹ * h z * log (-z) := by
  have heq : regularizedCauchyIntegrand h z =ᵐ[halfLineMeasure]
      (fun q : ℝ => h (q : ℂ) / ((q : ℂ) - z) -
        h z * (((q : ℂ) - z)⁻¹ - (1 + (q : ℂ))⁻¹)) := by
    filter_upwards [show ∀ᵐ q ∂halfLineMeasure, q ∈ Ioi (0 : ℝ) from
      ae_restrict_mem measurableSet_Ioi] with q hq
    have hqz : (q : ℂ) - z ≠ 0 := slitPlane_ne_zero (real_sub_mem_slitPlane hz hq.le)
    have hzq : z ≠ (q : ℂ) := by
      intro heq
      exact hqz (by rw [heq, sub_self])
    have hq1 : 1 + (q : ℂ) ≠ 0 := by
      have : 0 < 1 + q := add_pos zero_lt_one hq
      exact_mod_cast this.ne'
    rw [regularizedCauchyIntegrand_eq hzq hq]
    field_simp
    ring
  unfold regularizedCauchy cauchyTransform
  rw [integral_congr_ae heq,
    integral_sub (integrable_cauchyTransform_integrand hz hLp)
      ((integrable_cauchyKernel_sub hz).const_mul (h z)),
    integral_const_mul, integral_cauchyKernel_sub hz]
  ring

end ComplexAnalysis

end BrackenMelloy
