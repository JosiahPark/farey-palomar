module

public import Farey

@[expose] public section

-- Re-export the selected paper results.
-- Axiom audit: only propext, Classical.choice, Quot.sound are permitted.

open Lean

elab "#check_axioms_farey" : command => do
  let thms := [
    ``Farey.equation_1_1,
    ``Farey.lemma_2_1,
    ``Farey.theorem_3_1,
    ``Farey.lemma_4_1,
    ``Farey.theorem_4_3,
    ``Farey.corollary_4_4,
    ``Farey.theorem_5_1,
    ``Farey.lemma_7_2,
    ``Farey.theorem_7_3
  ]
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for thm in thms do
    let axioms ← collectAxioms thm
    for ax in axioms do
      unless permitted.contains ax do
        throwError "Forbidden axiom {ax} used in {thm}"

#check_axioms_farey
