import Stagnation.Grow.Band
import Stagnation.Grow.Outside
import Stagnation.Early2.Lower
import Stagnation.Reduction
import Lean.Util.CollectAxioms

/-! Standalone check of the two growing-band estimates and of the
connection to the other half of the single-wave estimates. -/
open Stagnation

#print axioms Grow.frozen_law
#print axioms Grow.directions
#print axioms Grow.compare_slab
#print axioms Grow.trajectory
#print axioms Grow.growingBand
#print axioms Grow.outside

example : TheoremA ∧ TheoremB ∧ PropositionTimes :=
  remaining (fun _ hp _ ht => Grow.growingBand hp ht)
    (fun _ hp _ ht => Grow.outside hp ht)
    (fun _ => All.shortUpper) (fun _ => Early2.shortLower)

open Lean in
set_option maxHeartbeats 12000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut mods : Nat := 0
  let mut decls : Nat := 0
  let mut found : Array Name := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Stagnation.Grow).isPrefixOf name then
      mods := mods + 1
      for d in data.constants do
        decls := decls + 1
        for ax in ← collectAxioms d.name do
          unless allowed.contains ax do
            throwError "Unapproved axiom {ax} in {d.name}"
          unless found.contains ax do found := found.push ax
  if decls == 0 then throwError "No declarations found"
  logInfo m!"Audited {decls} declarations in {mods} Grow modules. Axioms used {found}"
