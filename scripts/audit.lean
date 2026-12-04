module

import Solution
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let claims := [``XuSimplex.uniform_bound, ``XuDefinition.maximum_one,
    ``XuDefinition.agrees, ``XuCoefficients.paperR_eq,
    ``XuExtrema.bound_iff_equal_coordinates, ``XuLarge.odd_mass_large,
    ``XuWeights.total_weight, ``XuWeights.signed_weight, ``XuOriginal.balanced_original]
  for claim in claims do
    let axioms ← collectAxioms claim
    for ax in axioms do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {claim}"
    logInfo m!"{claim}: {axioms}"
