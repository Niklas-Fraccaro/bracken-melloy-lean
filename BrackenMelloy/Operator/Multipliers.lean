module

public import BrackenMelloy.Basic
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

/-!
# Bounded multipliers and the logarithmic-coordinate operator

The Fourier transform used here is mathlib's unitary transform with kernel
`exp (-2 * π * I * x * t)`. Thus the paper's frequency is `ξ = 2 * π * t`
and its symbol `1 / (1 + exp (-2 * π * ξ))` becomes
`1 / (1 + exp (-4 * π ^ 2 * t))`.

Multiplication is defined on actual `Lp` equivalence classes through Hölder's
inequality. No pointwise choice of an `Lp` representative is part of the API.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexInnerProductSpace InnerProductSpace ComplexOrder ENNReal

namespace BrackenMelloy

section Multiplication

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Multiplication by an essentially bounded complex function on `L²(μ)`. -/
def mulL2 (m : α → ℂ) (hm : MemLp m ∞ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 (hm.toLp m)

theorem mulL2_coeFn (m : α → ℂ) (hm : MemLp m ∞ μ) (f : Lp ℂ 2 μ) :
    mulL2 m hm f =ᵐ[μ] fun x => m x * f x := by
  refine ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (hm.toLp m) f).trans ?_
  filter_upwards [MemLp.coeFn_toLp hm] with x hx
  simp [hx]

theorem mulL2_norm_le (m : α → ℂ) (hm : MemLp m ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, ‖m x‖ ≤ C) : ‖mulL2 m hm‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulL2_coeFn m hm f, hbound] with x hx hmx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hmx (norm_nonneg _)

theorem mulL2_congr {m n : α → ℂ} (hm : MemLp m ∞ μ) (hn : MemLp n ∞ μ)
    (h : m =ᵐ[μ] n) : mulL2 m hm = mulL2 n hn := by
  ext f
  filter_upwards [mulL2_coeFn m hm f, mulL2_coeFn n hn f, h] with x hx hy hxy
  simp only [hx, hy, hxy]

theorem memLp_top_const (c : ℂ) : MemLp (fun _ : α => c) ∞ μ :=
  memLp_top_of_bound aestronglyMeasurable_const ‖c‖ (.of_forall fun _ => le_rfl)

@[simp] theorem mulL2_one : mulL2 (fun _ : α => 1) (memLp_top_const 1) =
    (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  ext f
  filter_upwards [mulL2_coeFn (fun _ => 1) (memLp_top_const 1) f] with x hx
  simpa using hx

theorem mulL2_add (m n : α → ℂ) (hm : MemLp m ∞ μ) (hn : MemLp n ∞ μ) :
    mulL2 (m + n) (hm.add hn) = mulL2 m hm + mulL2 n hn := by
  ext f
  change ⇑(mulL2 (m + n) (hm.add hn) f) =ᵐ[μ] ⇑(mulL2 m hm f + mulL2 n hn f)
  filter_upwards [mulL2_coeFn (m + n) (hm.add hn) f,
    mulL2_coeFn m hm f, mulL2_coeFn n hn f,
    Lp.coeFn_add (mulL2 m hm f) (mulL2 n hn f)] with x hsum hm hn hadd
  simp only [hsum, hadd, Pi.add_apply, hm, hn, add_mul]

theorem mulL2_sub (m n : α → ℂ) (hm : MemLp m ∞ μ) (hn : MemLp n ∞ μ) :
    mulL2 (m - n) (hm.sub hn) = mulL2 m hm - mulL2 n hn := by
  ext f
  change ⇑(mulL2 (m - n) (hm.sub hn) f) =ᵐ[μ] ⇑(mulL2 m hm f - mulL2 n hn f)
  filter_upwards [mulL2_coeFn (m - n) (hm.sub hn) f,
    mulL2_coeFn m hm f, mulL2_coeFn n hn f,
    Lp.coeFn_sub (mulL2 m hm f) (mulL2 n hn f)] with x hsum hm hn hsub
  simp only [hsum, hsub, Pi.sub_apply, hm, hn, sub_mul]

theorem mulL2_mul (m n : α → ℂ) (hm : MemLp m ∞ μ) (hn : MemLp n ∞ μ) :
    mulL2 (m * n) (hm.mul hn) = mulL2 m hm * mulL2 n hn := by
  ext f
  filter_upwards [mulL2_coeFn (m * n) (hm.mul hn) f,
    mulL2_coeFn m hm (mulL2 n hn f), mulL2_coeFn n hn f] with x hmn hm hn
  simp [hmn, hm, hn, mul_assoc]

theorem star_mulL2 (m : α → ℂ) (hm : MemLp m ∞ μ) :
    star (mulL2 m hm) = mulL2 (star m) hm.star := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro f g
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulL2_coeFn (star m) hm.star f, mulL2_coeFn m hm g] with x hf hg
  simp [hf, hg, mul_comm, mul_left_comm, mul_assoc]

theorem mulL2_isSelfAdjoint (m : α → ℂ) (hm : MemLp m ∞ μ)
    (hreal : ∀ᵐ x ∂μ, star (m x) = m x) : IsSelfAdjoint (mulL2 m hm) := by
  change star (mulL2 m hm) = mulL2 m hm
  rw [star_mulL2]
  exact mulL2_congr hm.star hm hreal

theorem mulL2_nonneg (m : α → ℂ) (hm : MemLp m ∞ μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ m x) : 0 ≤ mulL2 m hm := by
  apply ContinuousLinearMap.IsPositive.nonneg
  apply (ContinuousLinearMap.isPositive_iff' _).mpr
  refine ⟨mulL2_isSelfAdjoint m hm ?_, fun f => ?_⟩
  · exact hpos.mono fun _ hx => (IsSelfAdjoint.of_nonneg hx)
  · rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [mulL2_coeFn m hm f, hpos] with x hx hmx
    have heq : ⟪m x * f x, f x⟫_ℂ = m x * ⟪f x, f x⟫_ℂ := by
      change f x * (starRingEnd ℂ) (m x * f x) =
        m x * (f x * (starRingEnd ℂ) (f x))
      have hstar : (starRingEnd ℂ) (m x) = m x := IsSelfAdjoint.of_nonneg hmx
      rw [map_mul, hstar]
      ring
    rw [hx, heq]
    apply mul_nonneg hmx
    rw [inner_self_eq_norm_sq_to_K]
    positivity

theorem mulL2_le_one (m : α → ℂ) (hm : MemLp m ∞ μ)
    (hle : ∀ᵐ x ∂μ, m x ≤ 1) : mulL2 m hm ≤ 1 := by
  have h := mulL2_nonneg ((fun _ => 1) - m) ((memLp_top_const 1).sub hm)
    (hle.mono fun _ hx => sub_nonneg.mpr hx)
  rw [mulL2_sub _ _ (memLp_top_const 1) hm, mulL2_one] at h
  exact sub_nonneg.mp h

theorem mulL2_mem_unitary (m : α → ℂ) (hm : MemLp m ∞ μ)
    (hunit : ∀ᵐ x ∂μ, ‖m x‖ = 1) : mulL2 m hm ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  rw [Unitary.mem_iff, star_mulL2, ← mulL2_mul, ← mulL2_mul]
  constructor
  · refine (mulL2_congr _ (memLp_top_const 1) ?_).trans mulL2_one
    filter_upwards [hunit] with x hx
    change star (m x) * m x = 1
    simpa [RCLike.star_def, hx] using RCLike.conj_mul (m x)
  · refine (mulL2_congr _ (memLp_top_const 1) ?_).trans mulL2_one
    filter_upwards [hunit] with x hx
    change m x * star (m x) = 1
    simpa [RCLike.star_def, hx] using RCLike.mul_conj (m x)

end Multiplication

/-! ## The explicit phase and the symbols in mathlib's Fourier convention -/

/-- The phase `exp (i exp (2x))` in logarithmic coordinates. -/
def phase (x : ℝ) : ℂ := Complex.exp ((Real.exp (2 * x) : ℂ) * Complex.I)

@[fun_prop] theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem memLp_phase : MemLp phase ∞ volume :=
  memLp_top_of_bound continuous_phase.aestronglyMeasurable 1
    (.of_forall fun x => (norm_phase x).le)

/-- The unitary multiplication operator `V` of the paper. -/
def phaseOperator : LogH →L[ℂ] LogH := mulL2 phase memLp_phase

theorem phaseOperator_mem_unitary : phaseOperator ∈ unitary (LogH →L[ℂ] LogH) :=
  mulL2_mem_unitary phase memLp_phase (.of_forall norm_phase)

def phaseUnitary : unitary (LogH →L[ℂ] LogH) :=
  ⟨phaseOperator, phaseOperator_mem_unitary⟩

/-- Multiplication by the phase, as a unitary Hilbert-space equivalence. -/
def phaseEquiv : LogH ≃ₗᵢ[ℂ] LogH := Unitary.linearIsometryEquiv phaseUnitary

@[simp] theorem phaseEquiv_apply (f : LogH) : phaseEquiv f = phaseOperator f := rfl

theorem phaseOperator_coeFn (f : LogH) :
    phaseOperator f =ᵐ[volume] fun x => phase x * f x :=
  mulL2_coeFn _ _ _

/-- The paper's logistic symbol after the frequency substitution `ξ = 2πt`. -/
def aSymbol (t : ℝ) : ℝ := 1 / (1 + Real.exp (-4 * Real.pi ^ 2 * t))

def bSymbol (t : ℝ) : ℝ := 1 - aSymbol t

theorem aSymbol_pos (t : ℝ) : 0 < aSymbol t := by
  unfold aSymbol
  positivity

theorem aSymbol_le_one (t : ℝ) : aSymbol t ≤ 1 := by
  unfold aSymbol
  apply (div_le_one (by positivity)).mpr
  exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem bSymbol_nonneg (t : ℝ) : 0 ≤ bSymbol t := sub_nonneg.mpr (aSymbol_le_one t)

theorem bSymbol_le_one (t : ℝ) : bSymbol t ≤ 1 := by
  unfold bSymbol
  exact sub_le_self _ (aSymbol_pos t).le

@[fun_prop] theorem continuous_aSymbol : Continuous aSymbol := by
  unfold aSymbol
  apply Continuous.div₀ continuous_const (by fun_prop)
  intro t
  positivity

@[fun_prop] theorem continuous_bSymbol : Continuous bSymbol := by
  unfold bSymbol
  fun_prop

theorem memLp_aSymbol : MemLp (fun t => (aSymbol t : ℂ)) ∞ volume := by
  apply memLp_top_of_bound (continuous_aSymbol.ofReal.aestronglyMeasurable) 1
  exact .of_forall fun t => by simpa [abs_of_nonneg (aSymbol_pos t).le] using aSymbol_le_one t

theorem memLp_bSymbol : MemLp (fun t => (bSymbol t : ℂ)) ∞ volume := by
  apply memLp_top_of_bound (continuous_bSymbol.ofReal.aestronglyMeasurable) 1
  exact .of_forall fun t => by simpa [abs_of_nonneg (bSymbol_nonneg t)] using bSymbol_le_one t

/-! ## Fourier multipliers -/

/-- The native unitary Fourier transform, with exponent `-2πixt`. -/
def fourierL2 : LogH ≃ₗᵢ[ℂ] LogH := Lp.fourierTransformₗᵢ ℝ ℂ

def fourierOperator : LogH →L[ℂ] LogH := fourierL2

theorem fourierOperator_mem_unitary : fourierOperator ∈ unitary (LogH →L[ℂ] LogH) :=
  (Unitary.linearIsometryEquiv.symm fourierL2).property

/-- `ℱ⁻ M_m ℱ`, defined directly as a bounded operator on `L²(ℝ)`. -/
def fourierMultiplier (m : ℝ → ℂ) (hm : MemLp m ∞ volume) : LogH →L[ℂ] LogH :=
  star fourierOperator * mulL2 m hm * fourierOperator

theorem fourierMultiplier_apply (m : ℝ → ℂ) (hm : MemLp m ∞ volume) (f : LogH) :
    fourierMultiplier m hm f = fourierL2.symm (mulL2 m hm (fourierL2 f)) := by
  simp [fourierMultiplier, fourierOperator]

theorem fourierMultiplier_congr {m n : ℝ → ℂ}
    (hm : MemLp m ∞ volume) (hn : MemLp n ∞ volume) (h : m =ᵐ[volume] n) :
    fourierMultiplier m hm = fourierMultiplier n hn := by
  unfold fourierMultiplier
  rw [mulL2_congr hm hn h]

@[simp] theorem fourierMultiplier_one :
    fourierMultiplier (fun _ => 1) (memLp_top_const 1) = 1 := by
  simp [fourierMultiplier, Unitary.star_mul_self_of_mem fourierOperator_mem_unitary]

theorem fourierMultiplier_sub (m n : ℝ → ℂ)
    (hm : MemLp m ∞ volume) (hn : MemLp n ∞ volume) :
    fourierMultiplier (m - n) (hm.sub hn) =
      fourierMultiplier m hm - fourierMultiplier n hn := by
  simp [fourierMultiplier, mulL2_sub m n hm hn, mul_sub, sub_mul]

theorem fourierMultiplier_nonneg (m : ℝ → ℂ) (hm : MemLp m ∞ volume)
    (hpos : ∀ᵐ t ∂volume, 0 ≤ m t) : 0 ≤ fourierMultiplier m hm :=
  star_left_conjugate_nonneg (mulL2_nonneg m hm hpos) fourierOperator

theorem fourierMultiplier_le_one (m : ℝ → ℂ) (hm : MemLp m ∞ volume)
    (hle : ∀ᵐ t ∂volume, m t ≤ 1) : fourierMultiplier m hm ≤ 1 := by
  simpa [fourierMultiplier, Unitary.star_mul_self_of_mem fourierOperator_mem_unitary] using
    star_left_conjugate_le_conjugate (mulL2_le_one m hm hle) fourierOperator

def aFourier : LogH →L[ℂ] LogH := fourierMultiplier (fun t => (aSymbol t : ℂ)) memLp_aSymbol

def bFourier : LogH →L[ℂ] LogH := fourierMultiplier (fun t => (bSymbol t : ℂ)) memLp_bSymbol

theorem bFourier_eq_one_sub : bFourier = 1 - aFourier := by
  have hcast : (fun t => (bSymbol t : ℂ)) = (fun _ => (1 : ℂ)) - (fun t => (aSymbol t : ℂ)) := by
    ext t
    simp [bSymbol]
  calc
    bFourier = fourierMultiplier ((fun _ => 1) - (fun t => (aSymbol t : ℂ)))
        ((memLp_top_const 1).sub memLp_aSymbol) :=
      fourierMultiplier_congr _ _ (.of_forall fun t => congrFun hcast t)
    _ = 1 - aFourier := by
      rw [fourierMultiplier_sub _ _ (memLp_top_const 1) memLp_aSymbol, fourierMultiplier_one]
      rfl

theorem aFourier_nonneg : 0 ≤ aFourier := by
  apply fourierMultiplier_nonneg
  exact .of_forall fun t => by exact_mod_cast (aSymbol_pos t).le

theorem bFourier_nonneg : 0 ≤ bFourier := by
  apply fourierMultiplier_nonneg
  exact .of_forall fun t => by exact_mod_cast bSymbol_nonneg t

theorem aFourier_le_one : aFourier ≤ 1 := by
  apply fourierMultiplier_le_one
  exact .of_forall fun t => by exact_mod_cast aSymbol_le_one t

theorem bFourier_le_one : bFourier ≤ 1 := by
  apply fourierMultiplier_le_one
  exact .of_forall fun t => by exact_mod_cast bSymbol_le_one t

theorem norm_aFourier_le_one : ‖aFourier‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg aFourier aFourier_nonneg).2 aFourier_le_one

theorem norm_bFourier_le_one : ‖bFourier‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg bFourier bFourier_nonneg).2 bFourier_le_one

/-! ## The bounded self-adjoint operator `A = P + Q - I` -/

def logP : LogH →L[ℂ] LogH := phaseOperator * aFourier * star phaseOperator

def logQ : LogH →L[ℂ] LogH := star phaseOperator * bFourier * phaseOperator

def logOperator : LogH →L[ℂ] LogH := logP + logQ - 1

theorem logOperator_eq_difference :
    logOperator = phaseOperator * aFourier * star phaseOperator -
      star phaseOperator * aFourier * phaseOperator := by
  unfold logOperator logP logQ
  rw [bFourier_eq_one_sub, mul_sub, sub_mul, mul_one,
    Unitary.star_mul_self_of_mem phaseOperator_mem_unitary]
  abel

theorem logP_nonneg : 0 ≤ logP :=
  star_right_conjugate_nonneg aFourier_nonneg phaseOperator

theorem logQ_nonneg : 0 ≤ logQ :=
  star_left_conjugate_nonneg bFourier_nonneg phaseOperator

theorem logP_le_one : logP ≤ 1 := by
  simpa [logP, Unitary.mul_star_self_of_mem phaseOperator_mem_unitary] using
    star_right_conjugate_le_conjugate aFourier_le_one phaseOperator

theorem logQ_le_one : logQ ≤ 1 := by
  simpa [logQ, Unitary.star_mul_self_of_mem phaseOperator_mem_unitary] using
    star_left_conjugate_le_conjugate bFourier_le_one phaseOperator

theorem norm_logP_le_one : ‖logP‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg logP logP_nonneg).2 logP_le_one

theorem norm_logQ_le_one : ‖logQ‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg logQ logQ_nonneg).2 logQ_le_one

theorem logOperator_isSelfAdjoint : IsSelfAdjoint logOperator :=
  ((IsSelfAdjoint.of_nonneg logP_nonneg).add (IsSelfAdjoint.of_nonneg logQ_nonneg)).sub
    (IsSelfAdjoint.one _)

theorem neg_one_le_logOperator : -1 ≤ logOperator := by
  change -1 ≤ logP + logQ - 1
  simpa using sub_le_sub_right (add_nonneg logP_nonneg logQ_nonneg) 1

theorem logOperator_le_one : logOperator ≤ 1 := by
  change logP + logQ - 1 ≤ 1
  simpa using sub_le_sub_right (add_le_add logP_le_one logQ_le_one) 1

theorem norm_logOperator_le_one : ‖logOperator‖ ≤ 1 := by
  have h := IsSelfAdjoint.norm_le_max_of_le_of_le
    neg_one_le_logOperator logOperator_le_one logOperator_isSelfAdjoint
  apply h.trans
  rw [norm_neg, max_self]
  exact ContinuousLinearMap.norm_id_le

end BrackenMelloy
