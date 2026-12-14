import BrackenMelloy
import Lean

/-!
The expected diagnostics make the axiom audit executable: this file fails
if any of the three main results acquires an additional axiom, including
`sorryAx`. The remaining commands display the same audit for central inputs.
-/

/-- info: 'BrackenMelloy.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BrackenMelloy.theorem_1_1

/-- info: 'BrackenMelloy.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BrackenMelloy.theorem_1_2

/-- info: 'BrackenMelloy.corollary_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BrackenMelloy.corollary_1_3

#print axioms BrackenMelloy.theorem_1_1
#print axioms BrackenMelloy.theorem_1_2
#print axioms BrackenMelloy.corollary_1_3
#print axioms BrackenMelloy.existsUnique_bounded_sineKernel_extension
#print axioms BrackenMelloy.backflowOperator_isKernelOperator
#print axioms BrackenMelloy.isCompactOperator_backflowOperator_posPart
#print axioms BrackenMelloy.essentialSpectrum_backflowOperator
#print axioms BrackenMelloy.brackenMelloyConstant_pos_and_discrete
#print axioms BrackenMelloy.backflow_eigenfunction_entire
#print axioms BrackenMelloy.backflow_eigenfunction_origin_ne_zero
#print axioms BrackenMelloy.backflow_eigenvalue_simple
#print axioms BrackenMelloy.maximalEigenfunction_real
#print axioms BrackenMelloy.unit_maximizers_iff_phase

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let declarations := env.constants.map₁.foldl (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      if (`BrackenMelloy).isPrefixOf moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc
  if declarations.isEmpty then
    throwError "No BrackenMelloy declarations found to audit"
  let allowedAxioms := #[`propext, `Classical.choice, `Quot.sound]
  for name in declarations do
    for axiomName in (← collectAxioms name) do
      unless allowedAxioms.contains axiomName do
        throwError "{name} depends on unexpected axiom {axiomName}"
  logInfo m!"Checked the axioms of {declarations.size} BrackenMelloy declarations."
