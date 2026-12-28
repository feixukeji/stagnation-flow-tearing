import Stagnation
import Stagnation.All.Check
import Stagnation.Grow.Check
import Lean.Util.CollectAxioms

/- The first three names below are propositions, not proofs of them. -/
open Stagnation
#print axioms TheoremA
#print axioms TheoremB
#print axioms PropositionTimes
#print axioms data_norm
#print axioms G_max
#print axioms J_pos
#print axioms J_formula
#print axioms steady
#print axioms H_gamma
#print axioms Layer.cost_eq
#print axioms layerLaw
#print axioms H_convex
#print axioms H_cont
#print axioms H_anti
#print axioms H_top
#print axioms root_cont
#print axioms root_origin
#print axioms root_decay
#print axioms rate_large
#print axioms rate_small
#print axioms maxima
#print axioms B_slope
#print axioms B_optimizers
#print axioms B_lip
#print axioms I_unique
#print axioms m_unique
#print axioms band_integral
#print axioms kappa_quarter
#print axioms V_cont
#print axioms V_negative
#print axioms Stagnation.ground_state
#print axioms Q_profile
#print axioms Q_self
#print axioms outer_coercive
#print axioms mixed_mass
#print axioms outer_ode
#print axioms outer_weak_limit
#print axioms inverse_square
#print axioms Comoving.both_parities
#print axioms Comoving.differential_iff_mild
#print axioms Comoving.frequency_band
#print axioms Comoving.magnetic_cross
#print axioms Comoving.frequency_uniform
#print axioms Comoving.packet_bound_iff
#print axioms Comoving.tested_wellposed
#print axioms Comoving.vort_deriv
#print axioms Wave.solK_iff
#print axioms Wave.physical_norm
#print axioms Wave.initial_norm
#print axioms Wave.block_wellposed
#print axioms Wave.block_cont
#print axioms Wave.a_recovered
#print axioms Wave.g_recovered
#print axioms Comoving.physical_flux
#print axioms Comoving.physical_vorticity
#print axioms Wave.solves_of_block
#print axioms Wave.block_of_solves
#print axioms Wave.wellposed
#print axioms Wave.uniform_bound
#print axioms Wave.gain_iff_packets
#print axioms Wave.flow_cont
#print axioms Wave.direct_norm
#print axioms Slices.sol_iff
#print axioms Slices.plancherel_data
#print axioms Slices.fourier_wellposed
#print axioms plane_evolves
#print axioms wellPosed
#print axioms M_exact
#print axioms M_crude
#print axioms M_from_gain
#print axioms M_zero
#print axioms safety_radius
#print axioms terminal_of_bands
#print axioms gap_of_outside
#print axioms wave_estimate
#print axioms short_of_modes
#print axioms remaining
#print axioms SplitEnergy.upper
#print axioms SplitEnergy.lower
#print axioms SplitEnergy.alignment
#print axioms radius
#print axioms times_of_B
#print axioms linear_of_estimates
#print axioms All.avg
#print axioms All.large
#print axioms All.odd
#print axioms All.high
#print axioms All.two
#print axioms All.small
#print axioms All.bounds
#print axioms Grow.Domain.root_iff
#print axioms Grow.Domain.frozen
#print axioms Grow.N_eq
#print axioms Grow.positive
#print axioms Grow.frozen_law
#print axioms Grow.directions
#print axioms Grow.compare_slab
#print axioms Grow.trajectory
#print axioms Grow.growingBand
#print axioms Grow.outside
#print axioms All.shortUpper
#print axioms Early2.shortLower
#print axioms solves_of_fourier
#print axioms Cartesian.unique
#print axioms fourier_of_solves
#print axioms solves_iff_fourier
#print axioms linear_evolves
#print axioms evolution_eq_linear
#print axioms _root_.linear

-- Check every declaration, including auxiliary and private ones.
open Lean in
set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut mods : Nat := 0
  let mut decls : Nat := 0
  let mut found : Array Name := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Stagnation).isPrefixOf name || (`Tearing).isPrefixOf name || name == `MathlibImports then
      mods := mods + 1
      for d in data.constants do
        decls := decls + 1
        let axioms ← collectAxioms d.name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unapproved axiom {ax} in {d.name}"
          unless found.contains ax do found := found.push ax
  if mods != 325 then throwError "Expected 325 local modules, found {mods}"
  logInfo m!"Audited {decls} declarations in {mods} modules. Axioms used {found}"
