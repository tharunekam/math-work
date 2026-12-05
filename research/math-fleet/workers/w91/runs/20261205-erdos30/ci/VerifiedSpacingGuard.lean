import SingerCyclicLags
import SingerSmoothedLags
import SingerUniformFourier
import SingerStationaryLags
import SingerCyclicDeficit
import SingerOneGap
import SingerCumulativeLags
import SingerScoreEnvelope
import SingerTerminalBound
import FiniteSidonSpacing
import CyclicGapInterval
import Singer707Interval
import SingerElementaryInterval
import SingerShortGapPairs
import SingerGapProfile
import SingerTriangularBlocks
import SingerFiniteMargin
import SingerAllOrders
import BoseFiniteMargin
import BoseShortCoverage
import BoseAllOrders
import EmptyArcSpacing
import BoseCoveredSpacing
import BoseIntegerCoverage
import PrimePowerEnvelope
import CyclicLagCrop
import CyclicLagExclusion

#print axioms W91.SingerCyclicLags.exists_ordered_labels
#print axioms W91.SingerCyclicLags.sum_distance
#print axioms W91.SingerCyclicLags.distance_eq_sum_gaps
#print axioms W91.SingerCyclicLags.distance_bounds
#print axioms W91.SingerCyclicLags.lag_injective
#print axioms W91.SingerCyclicLags.normalized_mean
#print axioms W91.SingerCyclicLags.nine_lag_facts
#print axioms W91.SingerCyclicLags.nine_lags_of_finset
#print axioms W91.SingerSmoothedLags.disjoint_cells
#print axioms W91.SingerSmoothedLags.density_le_height
#print axioms W91.SingerSmoothedLags.density_nonneg
#print axioms W91.SingerSmoothedLags.density_integrable
#print axioms W91.SingerSmoothedLags.mass
#print axioms W91.SingerSmoothedLags.first_moment
#print axioms W91.SingerSmoothedLags.lag_mass
#print axioms W91.SingerSmoothedLags.lag_first_moment
#print axioms W91.SingerSmoothedLags.sum_lagDensity_le_one
#print axioms W91.SingerUniformFourier.box_test
#print axioms W91.SingerUniformFourier.density_test
#print axioms W91.SingerUniformFourier.box_cosine
#print axioms W91.SingerUniformFourier.lag_cosine
#print axioms W91.SingerUniformFourier.sinc_damping
#print axioms W91.SingerStationaryLags.distance_add
#print axioms W91.SingerStationaryLags.raw_tenScore_nonneg
#print axioms W91.SingerStationaryLags.smoothed_tenScore_nonneg
#print axioms W91.SingerCyclicDeficit.lag_cell_bounds
#print axioms W91.SingerCyclicDeficit.lagDensity_zero_outside
#print axioms W91.SingerCyclicDeficit.cell_lower_with_cost
#print axioms W91.SingerCyclicDeficit.raw_cost_le_deficit
#print axioms W91.SingerCyclicDeficit.mean_total_cost_le
#print axioms W91.SingerCyclicDeficit.short_lag_integrals
#print axioms W91.SingerOneGap.primitive_area
#print axioms W91.SingerOneGap.hinge_primitive
#print axioms W91.SingerOneGap.compare_one_gap
#print axioms W91.SingerOneGap.actual_one_gap
#print axioms W91.SingerCumulativeLags.lag_support
#print axioms W91.SingerCumulativeLags.signed_integrable
#print axioms W91.SingerCumulativeLags.signed_moments
#print axioms W91.SingerCumulativeLags.D_left
#print axioms W91.SingerCumulativeLags.D_continuous
#print axioms W91.SingerCumulativeLags.D_ac
#print axioms W91.SingerCumulativeLags.D_left_zero
#print axioms W91.SingerCumulativeLags.paired_actual
#print axioms W91.SingerCumulativeLags.first_l1
#print axioms W91.SingerCumulativeLags.later_l1
#print axioms W91.SingerScoreEnvelope.actual_upperScore_nonneg
#print axioms W91.SingerTerminalBound.weighted_budget_le
#print axioms W91.SingerTerminalBound.upperScore_negative
#print axioms W91.FiniteSidonSpacing.ordered_gap
#print axioms W91.FiniteSidonSpacing.finite_sidon_gap
#print axioms W91.CyclicGapInterval.no_mark_inside
#print axioms W91.CyclicGapInterval.crop_at_gap
#print axioms W91.CyclicGapInterval.ratio_crop
#print axioms W91.CyclicGapInterval.finite_interval
#print axioms W91.CyclicGapInterval.singer_count_crop
#print axioms W91.CyclicGapInterval.bose_count_crop
#print axioms W91.CyclicGapInterval.singer_large
#print axioms W91.CyclicGapInterval.bose_large
#print axioms W91.CyclicGapInterval.bose_all_orders
#print axioms W91.CyclicGapInterval.two_pow_24
#print axioms W91.Singer707Interval.residue_ruler
#print axioms W91.Singer707Interval.prime_power_modular_ruler
#print axioms W91.Singer707Interval.prime_power_interval
#print axioms W91.SingerElementaryInterval.constant_cap
#print axioms W91.SingerElementaryInterval.singer_gap
#print axioms W91.SingerElementaryInterval.prime_power_interval
#print axioms W91.SingerShortGapPairs.end_gaps_le
#print axioms W91.SingerShortGapPairs.reversed_arcs
#print axioms W91.SingerShortGapPairs.triangular
#print axioms W91.SingerShortGapPairs.all_distances
#print axioms W91.SingerShortGapPairs.complete_triangular
#print axioms W91.SingerGapProfile.lowMass_eq
#print axioms W91.SingerGapProfile.cap_with_profile
#print axioms W91.SingerTriangularBlocks.twice_tri
#print axioms W91.SingerTriangularBlocks.sum_blocks
#print axioms W91.SingerTriangularBlocks.decompose
#print axioms W91.SingerTriangularBlocks.finite_margin
#print axioms W91.SingerFiniteMargin.represented_margin
#print axioms W91.SingerFiniteMargin.singer_finite
#print axioms W91.SingerFiniteMargin.prime_power_interval_finite
#print axioms W91.SingerAllOrders.prime_power_interval
#print axioms W91.BoseFiniteMargin.bose_finite
#print axioms W91.BoseShortCoverage.index_dvd_of_base
#print axioms W91.BoseShortCoverage.shifted_ruler
#print axioms W91.BoseShortCoverage.finite_field_ruler
#print axioms W91.BoseShortCoverage.prime_power_ruler
#print axioms W91.BoseShortCoverage.ordered_rep
#print axioms W91.BoseAllOrders.prime_power_gap
#print axioms W91.EmptyArcSpacing.gap_of_empty
#print axioms W91.EmptyArcSpacing.empty_iff_gap
#print axioms W91.EmptyArcSpacing.quadratic_gap
#print axioms W91.BoseShortCoverage.predecessor_product
#print axioms W91.BoseShortCoverage.shifted_ruler_fixed
#print axioms W91.BoseShortCoverage.quadratic_parameters
#print axioms W91.BoseCoveredSpacing.window_on_image
#print axioms W91.BoseCoveredSpacing.fixed_ruler
#print axioms W91.BoseCoveredSpacing.prime_power_gap
#print axioms W91.BoseIntegerCoverage.start_unique
#print axioms W91.BoseIntegerCoverage.crop_short_distances
#print axioms W91.BoseIntegerCoverage.base_of_index_dvd
#print axioms W91.BoseIntegerCoverage.fixed_interval
#print axioms W91.BoseIntegerCoverage.prime_power_interval
#print axioms W91.BoseIntegerCoverage.order_three_interval
#print axioms W91.PrimePowerEnvelope.lower_envelope
#print axioms W91.PrimePowerEnvelope.excludes_product_interval
#print axioms W91.PrimePowerEnvelope.excludes_square_deficit_band
#print axioms W91.CyclicLagCrop.block_at
#print axioms W91.CyclicLagCrop.short_lag
#print axioms W91.CyclicLagCrop.of_modular
#print axioms W91.CyclicLagCrop.of_add_cyclic
#print axioms W91.CyclicLagCrop.of_field
#print axioms W91.CyclicLagCrop.of_prime_power
#print axioms W91.CyclicLagCrop.successor_square
#print axioms W91.CyclicLagCrop.two_sided_square
#print axioms W91.CyclicLagCrop.deficit_excludes_order
#print axioms W91.CyclicLagCrop.endpoint_le_iff
#print axioms W91.CyclicLagCrop.of_modular_budget
#print axioms W91.CyclicLagCrop.bose_endpoint_le_iff
#print axioms W91.CyclicLagCrop.of_prime_power_budget
#print axioms W91.CyclicLagCrop.excludes_through_floor
