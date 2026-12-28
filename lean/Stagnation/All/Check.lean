import Stagnation.All.Linear
import Stagnation.Plane.Equivalence
import Lean.Util.CollectAxioms

open Stagnation
#print axioms All.bounds
#print axioms All.shortUpper
#print axioms Early2.shortLower
#print axioms solves_iff_fourier
#print axioms linear_evolves
#print axioms _root_.linear

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut mods : Nat := 0
  let mut decls : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Stagnation.All).isPrefixOf name || (`Stagnation.Early2).isPrefixOf name ||
        (`Stagnation.Plane).isPrefixOf name then
      mods := mods + 1
      for d in data.constants do
        decls := decls + 1
        for ax in ← collectAxioms d.name do
          unless allowed.contains ax do
            throwError "Unapproved axiom {ax} in {d.name}"
  if decls == 0 then throwError "No declarations found"
  logInfo m!"Audited {decls} declarations in {mods} modules."
