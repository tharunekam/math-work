import Compact33
open Packing33Pilot
example (cert : ∀ x : Slot → Bool, compatible x → (selectedHoles x).card ≠ 14) : ¬ (type_of% @OMA.S_oeis_a214294.main) := disproof_of_exact_hole_refutation cert
#print axioms Packing33Pilot.area
#print axioms Packing33Pilot.exact_fourteen_subpacking
#print axioms Packing33Pilot.disproof_of_exact_hole_refutation
#print axioms Packing33Pilot.Primitive.physical
#print axioms Packing33Pilot.Rup.disproof_of_checked_trace
#print axioms Packing33Pilot.cutClause_physical
#print axioms Packing33Pilot.Rup.disproof_of_rules
#print axioms Packing33Pilot.P00.exclude_of_checked_trace
#print axioms Packing33Pilot.Rup.sample_input_valid
#print axioms Packing33Pilot.Rup.sample_input_identity
#print axioms Packing33Pilot.Rup.checked_p00_step_213590
#print axioms Packing33Pilot.Rup.p00_step_213590_physical
#print axioms Packing33Pilot.Rup.HintFree.verified_sound
#print axioms Packing33Pilot.Rup.HintFree.replays213590
#print axioms Packing33Pilot.Rup.HintFree.replays209395
#print axioms Packing33Pilot.Rup.HintFree.replays213735
#print axioms Packing33Pilot.Rup.HintFree.replays234602
#print axioms Packing33Pilot.Budget.minimum_at_most_seven
#print axioms Packing33Pilot.Budget.seven_shape
#print axioms Packing33Pilot.Budget.complete_cap_split
