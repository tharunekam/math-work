import Geometry35
import Sinz35
import Encoding35
import CounterGates35Review
import SignedGateAssembly35Review
import CounterLedgerConservation35Review
import CounterTemplateInstances35Review
import CounterTerminals35Review

#check Packing35.mem_board
#print axioms Packing35.mem_board
#check Packing35.mem_shape
#print axioms Packing35.mem_shape
#check Packing35.vCells_card
#print axioms Packing35.vCells_card
#check Packing35.covered_subset
#print axioms Packing35.covered_subset
#check Packing35.cover_card
#print axioms Packing35.cover_card
#check Packing35.area
#print axioms Packing35.area
#check Packing35.packing_subset
#print axioms Packing35.packing_subset
#check Packing35.exact_fifteen_subpacking
#print axioms Packing35.exact_fifteen_subpacking
#check Packing35.anchor_orient_injective
#print axioms Packing35.anchor_orient_injective
#check Packing35.slot_inj
#print axioms Packing35.slot_inj
#check Packing35.slot_legal
#print axioms Packing35.slot_legal
#check Packing35.shape_representable
#print axioms Packing35.shape_representable
#check Packing35.select_compatible
#print axioms Packing35.select_compatible
#check Packing35.projection_covers
#print axioms Packing35.projection_covers
#check Packing35.projection_holes
#print axioms Packing35.projection_holes
#check Packing35.upper_of_finite_bound
#print axioms Packing35.upper_of_finite_bound
#check Packing35.disproof_of_finite_bound
#print axioms Packing35.disproof_of_finite_bound
#check Packing35.disproof_of_exact_hole_refutation
#print axioms Packing35.disproof_of_exact_hole_refutation
#check Packing35.code_point
#print axioms Packing35.code_point
#check Packing35.point_inside
#print axioms Packing35.point_inside
#check Packing35.pointCode_inj
#print axioms Packing35.pointCode_inj
#check Packing35.encodedHoles_card
#print axioms Packing35.encodedHoles_card
#check Packing35.mem_encodedHoles
#print axioms Packing35.mem_encodedHoles
#check Packing35.prefix_succ
#print axioms Packing35.prefix_succ
#check Packing35.prefix_le_total
#print axioms Packing35.prefix_le_total
#check Packing35.prefix_mono_succ
#print axioms Packing35.prefix_mono_succ
#check Packing35.counter_seed
#print axioms Packing35.counter_seed
#check Packing35.counter_carry
#print axioms Packing35.counter_carry
#check Packing35.counter_step
#print axioms Packing35.counter_step
#check Packing35.counter_overflow
#print axioms Packing35.counter_overflow
#check Packing35.slotCode_lt
#print axioms Packing35.slotCode_lt
#check Packing35.slotCode_inj
#print axioms Packing35.slotCode_inj
#check Packing35.varCode_inj
#print axioms Packing35.varCode_inj
#check Packing35.slotsAt_iff
#print axioms Packing35.slotsAt_iff
#check Packing35.Primitive.physical
#print axioms Packing35.Primitive.physical
#check Packing35.formula_physical
#print axioms Packing35.formula_physical
#check Packing35.disproof_of_unsat
#print axioms Packing35.disproof_of_unsat
#check Packing35.CounterGatesReview.half_formula_iff
#print axioms Packing35.CounterGatesReview.half_formula_iff
#check Packing35.CounterGatesReview.full_formula_iff
#print axioms Packing35.CounterGatesReview.full_formula_iff
#check Packing35.CounterGatesReview.half_addition
#print axioms Packing35.CounterGatesReview.half_addition
#check Packing35.CounterGatesReview.full_addition
#print axioms Packing35.CounterGatesReview.full_addition
#check Packing35.CounterGatesReview.half_extension
#print axioms Packing35.CounterGatesReview.half_extension
#check Packing35.CounterGatesReview.full_extension
#print axioms Packing35.CounterGatesReview.full_extension
#check Packing35.SignedGateAssemblyReview.substituteLiteral_eval
#print axioms Packing35.SignedGateAssemblyReview.substituteLiteral_eval
#check Packing35.SignedGateAssemblyReview.substituteClause_eval
#print axioms Packing35.SignedGateAssemblyReview.substituteClause_eval
#check Packing35.SignedGateAssemblyReview.substituteCNF_eval
#print axioms Packing35.SignedGateAssemblyReview.substituteCNF_eval
#check Packing35.SignedGateAssemblyReview.halfInstance_iff
#print axioms Packing35.SignedGateAssemblyReview.halfInstance_iff
#check Packing35.SignedGateAssemblyReview.fullInstance_iff
#print axioms Packing35.SignedGateAssemblyReview.fullInstance_iff
#check Packing35.SignedGateAssemblyReview.gate_arithmetic
#print axioms Packing35.SignedGateAssemblyReview.gate_arithmetic
#check Packing35.SignedGateAssemblyReview.assemble_eval_iff
#print axioms Packing35.SignedGateAssemblyReview.assemble_eval_iff
#check Packing35.SignedGateAssemblyReview.assemble_arithmetic
#print axioms Packing35.SignedGateAssemblyReview.assemble_arithmetic
#check Packing35.SignedGateAssemblyReview.concrete_formula_eq
#print axioms Packing35.SignedGateAssemblyReview.concrete_formula_eq
#check Packing35.SignedGateAssemblyReview.concrete_outputs
#print axioms Packing35.SignedGateAssemblyReview.concrete_outputs
#check Packing35.SignedGateAssemblyReview.concrete_arithmetic
#print axioms Packing35.SignedGateAssemblyReview.concrete_arithmetic
#check Packing35.CounterLedgerConservationReview.gates_conserve
#print axioms Packing35.CounterLedgerConservationReview.gates_conserve
#check Packing35.CounterLedgerConservationReview.incidence_conserves
#print axioms Packing35.CounterLedgerConservationReview.incidence_conserves
#check Packing35.CounterTemplateInstancesReview.area_incidence
#print axioms Packing35.CounterTemplateInstancesReview.area_incidence
#check Packing35.CounterTemplateInstancesReview.axis_incidence
#print axioms Packing35.CounterTemplateInstancesReview.axis_incidence
#check Packing35.CounterTemplateInstancesReview.occurrence_lengths
#print axioms Packing35.CounterTemplateInstancesReview.occurrence_lengths
#check Packing35.CounterTemplateInstancesReview.incidence_map
#print axioms Packing35.CounterTemplateInstancesReview.incidence_map
#check Packing35.CounterTemplateInstancesReview.area_substituted_conservation
#print axioms Packing35.CounterTemplateInstancesReview.area_substituted_conservation
#check Packing35.CounterTemplateInstancesReview.axis_substituted_conservation
#print axioms Packing35.CounterTemplateInstancesReview.axis_substituted_conservation
#check Packing35.CounterTerminalsReview.area_terminal_iff
#print axioms Packing35.CounterTerminalsReview.area_terminal_iff
#check Packing35.CounterTerminalsReview.area_substitution_iff
#print axioms Packing35.CounterTerminalsReview.area_substitution_iff
#check Packing35.CounterTerminalsReview.axis_terminal_iff
#print axioms Packing35.CounterTerminalsReview.axis_terminal_iff
#check Packing35.CounterTerminalsReview.axis_substitution_iff
#print axioms Packing35.CounterTerminalsReview.axis_substitution_iff
