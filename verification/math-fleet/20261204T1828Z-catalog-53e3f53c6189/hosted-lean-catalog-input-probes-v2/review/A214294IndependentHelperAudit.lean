import CatalogRupCore
import CatalogRup35Review
import Geometry35
import Sinz35
import Encoding35
import Component35Review
import Projection35Review
import RegionEncoding35Review
import ConcreteCatalog35Review
import CornerIncidenceReview
import CatalogInput35
import CornerPrefixRowReview
import CornerPrefixFirstProbeReview
import CornerPrefixExteriorProbeReview
import CornerPrefixBoundaryProbeReview

#check Packing35.CatalogRupCore.bit_inj
#print axioms Packing35.CatalogRupCore.bit_inj
#check Packing35.CatalogRupCore.denied_mark
#print axioms Packing35.CatalogRupCore.denied_mark
#check Packing35.CatalogRupCore.denied_start
#print axioms Packing35.CatalogRupCore.denied_start
#check Packing35.CatalogRupCore.go_sound
#print axioms Packing35.CatalogRupCore.go_sound
#check Packing35.CatalogRupCore.validStep_sound
#print axioms Packing35.CatalogRupCore.validStep_sound
#check Packing35.CatalogRupCore.scan_at
#print axioms Packing35.CatalogRupCore.scan_at
#check Packing35.CatalogRupCore.scan_append
#print axioms Packing35.CatalogRupCore.scan_append
#check Packing35.CatalogRupCore.impossible
#print axioms Packing35.CatalogRupCore.impossible
#check Packing35.CatalogRupReview.step_sound
#print axioms Packing35.CatalogRupReview.step_sound
#check Packing35.CatalogRupReview.impossible
#print axioms Packing35.CatalogRupReview.impossible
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
#check Packing35.ComponentReview.uncovered_of_closed_small
#print axioms Packing35.ComponentReview.uncovered_of_closed_small
#check Packing35.ComponentReview.subset_holes_of_closed_small
#print axioms Packing35.ComponentReview.subset_holes_of_closed_small
#check Packing35.ComponentReview.impossible_of_catalog_separator
#print axioms Packing35.ComponentReview.impossible_of_catalog_separator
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
#check Packing35.ConcreteCatalogReview.mem_allSlots
#print axioms Packing35.ConcreteCatalogReview.mem_allSlots
#check Packing35.ConcreteCatalogReview.quadrant_inside
#print axioms Packing35.ConcreteCatalogReview.quadrant_inside
#check Packing35.ConcreteCatalogReview.slot_inside
#print axioms Packing35.ConcreteCatalogReview.slot_inside
#check Packing35.ConcreteCatalogReview.no_cross_spans
#print axioms Packing35.ConcreteCatalogReview.no_cross_spans
#check Packing35.ConcreteCatalogReview.quadrant_meeting_split
#print axioms Packing35.ConcreteCatalogReview.quadrant_meeting_split
#check Packing35.ConcreteCatalogReview.quadrant_catalog_complete
#print axioms Packing35.ConcreteCatalogReview.quadrant_catalog_complete
#check Packing35.ConcreteCatalogReview.quadrant_catalog_injective
#print axioms Packing35.ConcreteCatalogReview.quadrant_catalog_injective
#check Packing35.ConcreteCatalogReview.quadrant_formula_physical
#print axioms Packing35.ConcreteCatalogReview.quadrant_formula_physical
#check Packing35.ConcreteCatalogReview.internalCode_injective
#print axioms Packing35.ConcreteCatalogReview.internalCode_injective
#check Packing35.ConcreteCatalogReview.holeCode_injective
#print axioms Packing35.ConcreteCatalogReview.holeCode_injective
#check Packing35.ConcreteCatalogReview.internalCode_ne_holeCode
#print axioms Packing35.ConcreteCatalogReview.internalCode_ne_holeCode
#check Packing35.CornerIncidenceReview.point_mem
#print axioms Packing35.CornerIncidenceReview.point_mem
#check Packing35.CornerIncidenceReview.nw_inside
#print axioms Packing35.CornerIncidenceReview.nw_inside
#check Packing35.CornerIncidenceReview.selected_iff
#print axioms Packing35.CornerIncidenceReview.selected_iff
#check Packing35.CornerIncidenceReview.slots_nodup
#print axioms Packing35.CornerIncidenceReview.slots_nodup
#check Packing35.CornerIncidenceReview.catalog_nodup
#print axioms Packing35.CornerIncidenceReview.catalog_nodup
#check Packing35.CornerIncidenceReview.mem_catalog
#print axioms Packing35.CornerIncidenceReview.mem_catalog
#check Packing35.CornerIncidenceReview.catalog_length
#print axioms Packing35.CornerIncidenceReview.catalog_length
#check Packing35.CornerIncidenceReview.shapeAt_injective
#print axioms Packing35.CornerIncidenceReview.shapeAt_injective
#check Packing35.CornerIncidenceReview.catalog_complete
#print axioms Packing35.CornerIncidenceReview.catalog_complete
#check Packing35.CornerIncidenceReview.tileCode_injective
#print axioms Packing35.CornerIncidenceReview.tileCode_injective
#check Packing35.CornerIncidenceReview.holeCode_injective
#print axioms Packing35.CornerIncidenceReview.holeCode_injective
#check Packing35.CornerIncidenceReview.tileCode_ne_holeCode
#print axioms Packing35.CornerIncidenceReview.tileCode_ne_holeCode
#check Packing35.CornerIncidenceReview.physical_tile
#print axioms Packing35.CornerIncidenceReview.physical_tile
#check Packing35.CornerIncidenceReview.physical_hole
#print axioms Packing35.CornerIncidenceReview.physical_hole
#check Packing35.CornerIncidenceReview.physical_hole_nw
#print axioms Packing35.CornerIncidenceReview.physical_hole_nw
#check Packing35.CornerIncidenceReview.Primitive.physical
#print axioms Packing35.CornerIncidenceReview.Primitive.physical
#check Packing35.CornerIncidenceReview.tileCode_lt
#print axioms Packing35.CornerIncidenceReview.tileCode_lt
#check Packing35.CornerIncidenceReview.holeCode_lt
#print axioms Packing35.CornerIncidenceReview.holeCode_lt
#check Packing35.CornerIncidenceReview.Primitive.ids_bounded
#print axioms Packing35.CornerIncidenceReview.Primitive.ids_bounded
#check Packing35.CornerIncidenceReview.Primitive.physical_extension
#print axioms Packing35.CornerIncidenceReview.Primitive.physical_extension
#check Packing35.CornerIncidenceReview.formula_physical
#print axioms Packing35.CornerIncidenceReview.formula_physical
#check Packing35.CornerPrefixRowReview.check_sound
#print axioms Packing35.CornerPrefixRowReview.check_sound
#check Packing35.CornerPrefixProbeReview.saved_row_1
#print axioms Packing35.CornerPrefixProbeReview.saved_row_1
#check Packing35.CornerPrefixProbeReview.saved_row_2
#print axioms Packing35.CornerPrefixProbeReview.saved_row_2
#check Packing35.CornerPrefixProbeReview.saved_row_3
#print axioms Packing35.CornerPrefixProbeReview.saved_row_3
#check Packing35.CornerPrefixProbeReview.saved_row_4
#print axioms Packing35.CornerPrefixProbeReview.saved_row_4
#check Packing35.CornerPrefixProbeReview.saved_row_5
#print axioms Packing35.CornerPrefixProbeReview.saved_row_5
#check Packing35.CornerPrefixProbeReview.saved_row_6
#print axioms Packing35.CornerPrefixProbeReview.saved_row_6
#check Packing35.CornerPrefixProbeReview.saved_row_7
#print axioms Packing35.CornerPrefixProbeReview.saved_row_7
#check Packing35.CornerPrefixProbeReview.saved_row_8
#print axioms Packing35.CornerPrefixProbeReview.saved_row_8
#check Packing35.CornerPrefixProbeReview.saved_row_9
#print axioms Packing35.CornerPrefixProbeReview.saved_row_9
#check Packing35.CornerPrefixProbeReview.saved_row_10
#print axioms Packing35.CornerPrefixProbeReview.saved_row_10
#check Packing35.CornerPrefixProbeReview.saved_row_11
#print axioms Packing35.CornerPrefixProbeReview.saved_row_11
#check Packing35.CornerPrefixProbeReview.saved_row_12
#print axioms Packing35.CornerPrefixProbeReview.saved_row_12
#check Packing35.CornerPrefixProbeReview.saved_row_13
#print axioms Packing35.CornerPrefixProbeReview.saved_row_13
#check Packing35.CornerPrefixProbeReview.saved_row_14
#print axioms Packing35.CornerPrefixProbeReview.saved_row_14
#check Packing35.CornerPrefixProbeReview.saved_row_15
#print axioms Packing35.CornerPrefixProbeReview.saved_row_15
#check Packing35.CornerPrefixProbeReview.saved_row_16
#print axioms Packing35.CornerPrefixProbeReview.saved_row_16
#check Packing35.CornerPrefixProbeReview.saved_row_583
#print axioms Packing35.CornerPrefixProbeReview.saved_row_583
#check Packing35.CornerPrefixProbeReview.saved_row_1822
#print axioms Packing35.CornerPrefixProbeReview.saved_row_1822
#check Packing35.CornerPrefixProbeReview.saved_row_5135
#print axioms Packing35.CornerPrefixProbeReview.saved_row_5135
#check Packing35.CornerPrefixProbeReview.saved_row_53837
#print axioms Packing35.CornerPrefixProbeReview.saved_row_53837
#check Packing35.CornerPrefixProbeReview.saved_row_53838
#print axioms Packing35.CornerPrefixProbeReview.saved_row_53838
#check Packing35.CornerPrefixProbeReview.saved_row_53839
#print axioms Packing35.CornerPrefixProbeReview.saved_row_53839
#check Packing35.CornerPrefixProbeReview.saved_row_53840
#print axioms Packing35.CornerPrefixProbeReview.saved_row_53840
