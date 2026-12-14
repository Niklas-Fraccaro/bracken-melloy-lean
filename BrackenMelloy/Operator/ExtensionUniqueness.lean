/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Density of the original C_c^∞(0,∞) domain and uniqueness of the bounded
extension of the Bracken–Melloy sine-kernel operator.
-/
module

public import BrackenMelloy.Operator.TestDomain
public import BrackenMelloy.Operator.KernelClosure
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section

namespace BrackenMelloy

open MeasureTheory Set SchwartzMap Filter
open scoped ENNReal ContDiff Topology

/-- Inverse logarithmic pullback, extended by zero to the nonpositive line. -/
def positiveExpPull (g : ℝ → ℂ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (expPull g)

theorem support_positiveExpPull_subset (g : ℝ → ℂ) :
    Function.support (positiveExpPull g) ⊆ Real.exp '' tsupport g := by
  intro p hp
  have hpos : 0 < p := by
    by_contra hn
    exact hp (indicator_of_notMem hn (expPull g))
  have hg : g (Real.log p) ≠ 0 := by
    intro hgzero
    exact hp (by simp [positiveExpPull, expPull, hpos, hgzero])
  exact ⟨Real.log p, subset_tsupport g hg, Real.exp_log hpos⟩

theorem tsupport_positiveExpPull_subset {g : ℝ → ℂ} (hgc : HasCompactSupport g) :
    tsupport (positiveExpPull g) ⊆ Real.exp '' tsupport g :=
  closure_minimal (support_positiveExpPull_subset g) (hgc.image Real.continuous_exp).isClosed

theorem hasCompactSupport_positiveExpPull {g : ℝ → ℂ} (hgc : HasCompactSupport g) :
    HasCompactSupport (positiveExpPull g) :=
  HasCompactSupport.of_support_subset_isCompact (hgc.image Real.continuous_exp)
    (support_positiveExpPull_subset g)

theorem tsupport_positiveExpPull_pos {g : ℝ → ℂ} (hgc : HasCompactSupport g) :
    tsupport (positiveExpPull g) ⊆ Ioi (0 : ℝ) := by
  intro p hp
  obtain ⟨x, _, rfl⟩ := tsupport_positiveExpPull_subset hgc hp
  exact Real.exp_pos x

theorem contDiff_positiveExpPull {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) : ContDiff ℝ ∞ (positiveExpPull g) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0 < p
  · have hl : ContDiffAt ℝ ∞ Real.log p := Real.contDiffAt_log.mpr hp.ne'
    have he : ContDiffAt ℝ ∞ (fun q : ℝ => Real.exp (-Real.log q / 2)) p :=
      (hl.neg.div_const 2).exp
    have hs : ContDiffAt ℝ ∞ (expPull g) p :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p he).mul (hg.contDiffAt.comp p hl)
    apply hs.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hp] with q hq
    exact indicator_of_mem hq (expPull g)
  · have hnot : p ∉ tsupport (positiveExpPull g) :=
      fun h => hp (tsupport_positiveExpPull_pos hgc h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnot)

@[simp] theorem logPull_positiveExpPull (g : ℝ → ℂ) :
    logPull (positiveExpPull g) = g := by
  ext x
  change (Real.exp (x / 2) : ℂ) * (Ioi (0 : ℝ)).indicator (expPull g) (Real.exp x) = g x
  rw [indicator_of_mem (Real.exp_pos x)]
  exact logPull_expPull g x

/-- The paper's original test domain, represented on the real line. -/
abbrev PositiveCompactSmoothFunction :=
  {f : ℝ → ℂ // HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioi (0 : ℝ)}

def positiveCompactSmoothToH (f : PositiveCompactSmoothFunction) : H :=
  positiveTestToH f.1 f.2.2.1 f.2.1

def positiveTestOfLogTest (g : CompactSmoothFunction) : PositiveCompactSmoothFunction :=
  ⟨positiveExpPull g.1, hasCompactSupport_positiveExpPull g.2.1,
    contDiff_positiveExpPull g.2.2 g.2.1, tsupport_positiveExpPull_pos g.2.1⟩

theorem positiveTestOfLogTest_toH (g : CompactSmoothFunction) :
    positiveCompactSmoothToH (positiveTestOfLogTest g) =
      logCoordinates.symm (compactSmoothToLp g) := by
  apply logCoordinates.injective
  rw [logCoordinates.apply_symm_apply]
  change logCoordinates (positiveTestToH (positiveExpPull g.1)
    (contDiff_positiveExpPull g.2.2 g.2.1) (hasCompactSupport_positiveExpPull g.2.1)) = _
  rw [logCoordinates_positiveTest _ _ _ (tsupport_positiveExpPull_pos g.2.1)]
  apply Lp.ext
  filter_upwards [((hasCompactSupport_logPull (hasCompactSupport_positiveExpPull g.2.1)
      (tsupport_positiveExpPull_pos g.2.1)).toSchwartzMap
      (contDiff_logPull_of_contDiff (contDiff_positiveExpPull g.2.2 g.2.1))).coeFn_toLp
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume,
    (g.2.1.toSchwartzMap g.2.2).coeFn_toLp (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume]
    with x hx hy
  change compactSmoothToLp g x = g.1 x at hy
  rw [hx, hy]
  exact congrFun (logPull_positiveExpPull g.1) x

/-- Smooth compactly supported functions with support strictly inside the
positive half-line are dense in the original Hilbert space. -/
theorem denseRange_positiveCompactSmoothToH : DenseRange positiveCompactSmoothToH := by
  have hd : DenseRange (fun g : CompactSmoothFunction =>
      logCoordinates.symm (compactSmoothToLp g)) :=
    logCoordinates.symm.surjective.denseRange.comp denseRange_compactSmoothToLp
      logCoordinates.symm.continuous
  apply hd.mono
  rintro _ ⟨g, rfl⟩
  exact ⟨positiveTestOfLogTest g, positiveTestOfLogTest_toH g⟩

/-- The sine-kernel prescription on the original smooth positive test
domain determines at most one bounded linear operator on `H`. -/
theorem eq_backflowOperator_of_positiveTest_sine (C : H →L[ℂ] H)
    (hC : ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (_hpos : tsupport f ⊆ Ioi (0 : ℝ)),
      (C (positiveTestToH f hf hfc) : ℝ → ℂ) =ᵐ[halfLineMeasure]
        fun p => ∫ q : ℝ in Ioi 0,
          ((-Real.sin (p ^ 2 - q ^ 2) / (Real.pi * (p - q)) : ℝ) : ℂ) * f q) :
    C = backflowOperator := by
  apply ContinuousLinearMap.ext
  intro v
  refine denseRange_positiveCompactSmoothToH.induction_on v
    (isClosed_eq C.continuous backflowOperator.continuous) ?_
  intro f
  apply Lp.ext
  exact (hC f.1 f.2.2.1 f.2.1 f.2.2.2).trans
    (backflowOperator_positiveTest_sine_integral f.1 f.2.2.1 f.2.1 f.2.2.2).symm

/-- The literal operator prescription in equation (1.1), on its original
smooth compactly supported positive domain. -/
def HasOriginalSineKernel (C : H →L[ℂ] H) : Prop :=
  ∀ (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (_hpos : tsupport f ⊆ Ioi (0 : ℝ)),
    (C (positiveTestToH f hf hfc) : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun p => ∫ q : ℝ in Ioi 0,
        ((-Real.sin (p ^ 2 - q ^ 2) / (Real.pi * (p - q)) : ℝ) : ℂ) * f q

theorem backflowOperator_hasOriginalSineKernel : HasOriginalSineKernel backflowOperator :=
  backflowOperator_positiveTest_sine_integral

/-- Existence and uniqueness of the bounded extension of the paper's
original integral operator, before any spectral assertions are used. -/
theorem existsUnique_bounded_sineKernel_extension :
    ∃! C : H →L[ℂ] H, HasOriginalSineKernel C :=
  ⟨backflowOperator, backflowOperator_hasOriginalSineKernel,
    fun C hC => eq_backflowOperator_of_positiveTest_sine C hC⟩

end BrackenMelloy
