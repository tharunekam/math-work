import Geometry35
import Sinz35
import Encoding35
import Rup35
import CertificateBridge35
import Unit446Review
import Component35Review
import Corner9Review
import Projection35Review
import RegionEncoding35Review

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
#check Packing35.Rup.bit_inj
#print axioms Packing35.Rup.bit_inj
#check Packing35.Rup.denied_mark
#print axioms Packing35.Rup.denied_mark
#check Packing35.Rup.denied_start
#print axioms Packing35.Rup.denied_start
#check Packing35.Rup.go_sound
#print axioms Packing35.Rup.go_sound
#check Packing35.Rup.validStep_sound
#print axioms Packing35.Rup.validStep_sound
#check Packing35.Rup.scan_at
#print axioms Packing35.Rup.scan_at
#check Packing35.Rup.scan_append
#print axioms Packing35.Rup.scan_append
#check Packing35.Rup.impossible
#print axioms Packing35.Rup.impossible
#check Packing35.Rup.unsatMapped
#print axioms Packing35.Rup.unsatMapped
#check Packing35.Rup.disproof_of_checked_trace
#print axioms Packing35.Rup.disproof_of_checked_trace
#check Packing35.Unit446Review.checkedSteps
#print axioms Packing35.Unit446Review.checkedSteps
#check Packing35.Unit446Review.lastClause
#print axioms Packing35.Unit446Review.lastClause
#check Packing35.Unit446Review.unit446
#print axioms Packing35.Unit446Review.unit446
#check Packing35.ComponentReview.uncovered_of_closed_small
#print axioms Packing35.ComponentReview.uncovered_of_closed_small
#check Packing35.ComponentReview.subset_holes_of_closed_small
#print axioms Packing35.ComponentReview.subset_holes_of_closed_small
#check Packing35.ComponentReview.impossible_of_catalog_separator
#print axioms Packing35.ComponentReview.impossible_of_catalog_separator
#check Packing35.Corner9Review.checkedSteps
#print axioms Packing35.Corner9Review.checkedSteps
#check Packing35.Corner9Review.lastClause
#print axioms Packing35.Corner9Review.lastClause
#check Packing35.Corner9Review.not_satisfiable
#print axioms Packing35.Corner9Review.not_satisfiable
#check Packing35.ProjectionReview.project_subset
#print axioms Packing35.ProjectionReview.project_subset
#check Packing35.ProjectionReview.project_isPacking
#print axioms Packing35.ProjectionReview.project_isPacking
#check Packing35.ProjectionReview.project_covers
#print axioms Packing35.ProjectionReview.project_covers
#check Packing35.ProjectionReview.regionHoles_eq
#print axioms Packing35.ProjectionReview.regionHoles_eq
#check Packing35.ProjectionReview.packing_tile_size
#print axioms Packing35.ProjectionReview.packing_tile_size
#check Packing35.ProjectionReview.region_covered_or_hole
#print axioms Packing35.ProjectionReview.region_covered_or_hole
#check Packing35.ProjectionReview.region_hole_or_unique_tile
#print axioms Packing35.ProjectionReview.region_hole_or_unique_tile
#check Packing35.ProjectionReview.impossible_of_physical_catalog_separator
#print axioms Packing35.ProjectionReview.impossible_of_physical_catalog_separator
#check Packing35.RegionEncodingReview.project_tile_representable
#print axioms Packing35.RegionEncodingReview.project_tile_representable
#check Packing35.RegionEncodingReview.hole_value_iff
#print axioms Packing35.RegionEncodingReview.hole_value_iff
#check Packing35.RegionEncodingReview.Primitive.physical
#print axioms Packing35.RegionEncodingReview.Primitive.physical
#check Packing35.RegionEncodingReview.formula_physical
#print axioms Packing35.RegionEncodingReview.formula_physical
#check Packing35.RegionEncodingReview.physical_not_unsat_relabel
#print axioms Packing35.RegionEncodingReview.physical_not_unsat_relabel
