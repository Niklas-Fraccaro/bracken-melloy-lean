module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The Hilbert spaces and the meaning of an entire representative -/

@[expose] public section

noncomputable section

namespace BrackenMelloy

open MeasureTheory Set

/-- Lebesgue measure on the open positive half-line. -/
def halfLineMeasure : Measure ℝ := volume.restrict (Ioi 0)

/-- The Hilbert space in the paper. Values of an L² representative at individual
points, in particular at zero, carry no mathematical meaning. -/
abbrev H := Lp ℂ 2 halfLineMeasure

/-- The Hilbert space after taking logarithmic coordinates. -/
abbrev LogH := Lp (α := ℝ) ℂ 2 volume

/-- An entire function representing an L² equivalence class on the half-line. -/
def IsEntireRepresentative (f : H) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧ (fun p : ℝ => F (p : ℂ)) =ᵐ[halfLineMeasure] f

end BrackenMelloy
