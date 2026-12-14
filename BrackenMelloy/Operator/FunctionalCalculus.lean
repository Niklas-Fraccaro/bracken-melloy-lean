module

public import BrackenMelloy.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric

/-!
# Functional calculus on the two concrete Hilbert spaces

`Lp ℂ 2 μ` carries both its pointwise real scalar action and the real scalar
action obtained by restriction from `ℂ`. These agree mathematically, but their
instance terms need not be definitionally equal. We specialize the standard
Hilbert-space functional calculus before introducing the concrete `Lp` types.
Thus the positive and negative parts below are exactly mathlib's continuous
functional calculus, with no additional mathematical assumptions.
-/

@[expose] public section

noncomputable section

namespace BrackenMelloy

@[instance_reducible]
def hilbertOperatorPosPart (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : PosPart (E →L[ℂ] E) := inferInstance

@[instance_reducible]
def hilbertOperatorNegPart (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : NegPart (E →L[ℂ] E) := inferInstance

instance halfLineOperatorPosPart : PosPart (H →L[ℂ] H) := hilbertOperatorPosPart H
instance halfLineOperatorNegPart : NegPart (H →L[ℂ] H) := hilbertOperatorNegPart H
instance logOperatorPosPart : PosPart (LogH →L[ℂ] LogH) := hilbertOperatorPosPart LogH
instance logOperatorNegPart : NegPart (LogH →L[ℂ] LogH) := hilbertOperatorNegPart LogH

/-- A scalar identity stated before specializing the real scalar action on `Lp`. -/
theorem neg_one_smul_one_operator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :
    (-1 : ℝ) • (1 : E →L[ℂ] E) = -1 := by simp

end BrackenMelloy
