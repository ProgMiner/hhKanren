Require Import TermGroundCoding.
Check open_codes_injective.
Check open_decode_proof_term.
Fail Check open_encode_goal.

Require Import Pure.Herbrand.PureHerbrandSyntax.
Check herbrand_term.
Check herbrand_runtime_instantiate.
Check herbrand_runtime_injective.
Check herbrand_no_logical_representable.
Fail Check herbrand_ground_context.

Require Import Pure.PureGroundCoding.
Check herbrand_ground_context.
Check open_decode_encoded_context_rel.
Fail Check sequent_valid.
Fail Check uniform.

Require Import Pure.Herbrand.PureHerbrandWorlds.
Check herbrand_world.
Check herbrand_domain_future.

Require Import Pure.Herbrand.PureHerbrandModel.
Check herbrand_predicate_future.
Check herbrand_model.

Require Import Pure.Herbrand.PureHerbrandValuations.
Check herbrand_root_valuation_in.

Require Import Pure.Herbrand.PureHerbrandReflection.
Print Assumptions herbrand_reflection_availability.
