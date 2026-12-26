module

public import Farey
meta import Lean

/-! Check every declaration requested by Comparator, including split results. -/

open Lean in
run_cmd do
  let targets := [
    ``Farey.transport_formula,
    ``Farey.sobolev_eq_transport,
    ``Farey.lemma_2_1,
    ``Farey.laplace_singular_at_abscissa,
    ``Farey.laplace_abscissa_le_of_regular,
    ``Farey.sampled_singular_at_abscissa,
    ``Farey.mellin_singular_at_abscissa,
    ``Farey.theorem_3_1,
    ``Farey.lemma_4_1,
    ``Farey.lemma_4_1_unique,
    ``Farey.local_reciprocal,
    ``Farey.local_reciprocal_theta_unconditional,
    ``Farey.theorem_4_3,
    ``Farey.corollary_4_4,
    ``Farey.corollary_4_4_violations,
    ``Farey.mertens_transfer_of_profile,
    ``Farey.mertens_transfer_balazard,
    ``Farey.mertens_transfer_bfh,
    ``Farey.abs_smoothV_div_sqrt_le_of_rh,
    ``Farey.abs_quadJ_le_exp_of_rh,
    ``Farey.abs_quadJ_explicit_cutoff_of_rh,
    ``Farey.inertSmooth_le_exp_of_grh,
    ``Farey.inert_family_average_le_exp_of_grh,
    ``Farey.weak_mertens_iff_farey_integral,
    ``Farey.weak_farey_integral_iff_dyadic,
    ``Farey.lemma_7_2,
    ``Farey.theorem_7_3,
    ``Farey.theorem_7_3_exceptional,
    ``Farey.corollary_7_4
  ]
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for decl in targets do
    for ax in (← collectAxioms decl) do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
