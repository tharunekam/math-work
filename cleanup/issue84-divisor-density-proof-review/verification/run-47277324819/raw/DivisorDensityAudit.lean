import A071324Statement
import AlternatingDivisors
import DensityMedian
import BandRemoval
import FiniteBandCells
import PrimeShell
import PrimeLogBound
import SmoothBadBound
import SmoothPartCells
import GoodCells
import Separation
import ActualShellSeparation
import ShellBounds
import CellCoprimality
import CRTCells
import CRTDensity
import ShellCounts
import MedianAssembly
import ConcreteBandExclusion
import MedianProof
import TotientDensityTarget
import TotientArm
import DensityInMean
import PrimeTail
import ConditionalPrimeTail
import PrimeTailMarkov
import TotientCutoff
import DeficitApprox
import TwoPrimeGap
import DensityShell
import TwoPrimeBlocks
import DeficitBandLimit
import DeficitShellSeparation
import DeficitGoodCells
import PositiveProgression
import DeficitAssembly

#check A071324.MedianConjecture
#print axioms A071324.MedianConjecture
#check A071324.normalized_eq_reciprocals
#print axioms A071324.normalized_eq_reciprocals
#check A071324.cutoff_error
#print axioms A071324.cutoff_error
#check A071324.cutoff_periodic
#print axioms A071324.cutoff_periodic
#check A071324.cutoff_congr
#print axioms A071324.cutoff_congr
#check A071324.normalized_bounds
#print axioms A071324.normalized_bounds
#check A071324.prime_mul_separation
#print axioms A071324.prime_mul_separation
#check A071324.Density.tendsto_freq_periodic
#print axioms A071324.Density.tendsto_freq_periodic
#check A071324.Density.tail_has_density
#print axioms A071324.Density.tail_has_density
#check A071324.Density.exists_continuous_tail
#print axioms A071324.Density.exists_continuous_tail
#check A071324.Density.median_of_periodicApprox_smallBands
#print axioms A071324.Density.median_of_periodicApprox_smallBands
#check A071324.PrimeShell.primesBetween_eq_sdiff
#print axioms A071324.PrimeShell.primesBetween_eq_sdiff
#check A071324.PrimeShell.exists_half_le_reciprocalMass
#print axioms A071324.PrimeShell.exists_half_le_reciprocalMass
#check A071324.PrimeShell.reciprocalMass_eq_zero_of_le
#print axioms A071324.PrimeShell.reciprocalMass_eq_zero_of_le
#check A071324.PrimeShell.reciprocalMass_succ_le
#print axioms A071324.PrimeShell.reciprocalMass_succ_le
#check A071324.PrimeShell.exists_reciprocalMass_cutoff
#print axioms A071324.PrimeShell.exists_reciprocalMass_cutoff
#check A071324.CRT.card_cells
#print axioms A071324.CRT.card_cells
#check A071324.CRT.cellDensity_mul
#print axioms A071324.CRT.cellDensity_mul
#check A071324.CRT.cells_natCast
#print axioms A071324.CRT.cells_natCast
#check A071324.PrimeShell.prime_log_div_sum_le
#print axioms A071324.PrimeShell.prime_log_div_sum_le
#check A071324.PrimeShell.log_smoothPart
#print axioms A071324.PrimeShell.log_smoothPart
#check A071324.PrimeShell.sum_smoothLog_le
#print axioms A071324.PrimeShell.sum_smoothLog_le
#check A071324.Density.smallBands_of_bandExclusion
#print axioms A071324.Density.smallBands_of_bandExclusion
#check A071324.Density.smallBands_of_periodic_cutoff_exclusion
#print axioms A071324.Density.smallBands_of_periodic_cutoff_exclusion
#check A071324.PrimeShell.exists_shell_with_weight
#print axioms A071324.PrimeShell.exists_shell_with_weight
#check A071324.PrimeShell.inValuationCell_periodic
#print axioms A071324.PrimeShell.inValuationCell_periodic
#check A071324.PrimeShell.smoothPart_eq_iff_cell
#print axioms A071324.PrimeShell.smoothPart_eq_iff_cell
#check A071324.PrimeShell.dvd_iff_empty_shell
#print axioms A071324.PrimeShell.dvd_iff_empty_shell
#check A071324.PrimeShell.singletonShell_dvd_witness
#print axioms A071324.PrimeShell.singletonShell_dvd_witness
#check A071324.PrimeShell.select_shell_arm
#print axioms A071324.PrimeShell.select_shell_arm
#check A071324.Density.bandExclusion_of_finite_cells
#print axioms A071324.Density.bandExclusion_of_finite_cells
#check A071324.Density.sum_cell_density_ge_of_bad_bound
#print axioms A071324.Density.sum_cell_density_ge_of_bad_bound
#check A071324.PrimeShell.smoothPart_bad_fraction_le
#print axioms A071324.PrimeShell.smoothPart_bad_fraction_le
#check A071324.PrimeShell.actual_shell_separation
#print axioms A071324.PrimeShell.actual_shell_separation
#check A071324.CRT.tendsto_freq_inter
#print axioms A071324.CRT.tendsto_freq_inter
#check A071324.PrimeShell.tendsto_shellZero
#print axioms A071324.PrimeShell.tendsto_shellZero
#check A071324.PrimeShell.tendsto_shellOne
#print axioms A071324.PrimeShell.tendsto_shellOne
#check A071324.PrimeShell.tendsto_selectedShell_cell
#print axioms A071324.PrimeShell.tendsto_selectedShell_cell
#check A071324.canonical_bandExclusion
#print axioms A071324.canonical_bandExclusion
#check A071324.median_of_canonical_bandExclusion
#print axioms A071324.median_of_canonical_bandExclusion
#check A071324.median
#print axioms A071324.median
#check A382837Density.member
#print axioms A382837Density.member
#check A382837Density.frequency
#print axioms A382837Density.frequency
#check A382837Density.DensityExists
#print axioms A382837Density.DensityExists
#check A382837Density.totientRatio
#print axioms A382837Density.totientRatio
#check A382837Density.deficit
#print axioms A382837Density.deficit
#check A382837Density.member_iff_deficit_pos
#print axioms A382837Density.member_iff_deficit_pos
#check A382837Density.totientRatio_nonneg
#print axioms A382837Density.totientRatio_nonneg
#check A382837Density.totientRatio_mul_prime
#print axioms A382837Density.totientRatio_mul_prime
#check A382837Density.deficit_mul_prime_gap
#print axioms A382837Density.deficit_mul_prime_gap
#check A382837Density.SmallAt
#print axioms A382837Density.SmallAt
#check A382837Density.PeriodicApproxInDensity
#print axioms A382837Density.PeriodicApproxInDensity
#check A382837Density.threshold_error_le
#print axioms A382837Density.threshold_error_le
#check A382837Density.density_of_periodicApproxInDensity
#print axioms A382837Density.density_of_periodicApproxInDensity
#check A382837Density.weightedMean
#print axioms A382837Density.weightedMean
#check A382837Density.tailWindow
#print axioms A382837Density.tailWindow
#check A382837Density.primeTail
#print axioms A382837Density.primeTail
#check A382837Density.primeTail_nonneg
#print axioms A382837Density.primeTail_nonneg
#check A382837Density.weightedMean_add
#print axioms A382837Density.weightedMean_add
#check A382837Density.primeTail_eq_window
#print axioms A382837Density.primeTail_eq_window
#check A382837Density.weightedMean_primeTail_eq_window
#print axioms A382837Density.weightedMean_primeTail_eq_window
#check A382837Density.weightedMean_window
#print axioms A382837Density.weightedMean_window
#check A382837Density.tailWindow_split
#print axioms A382837Density.tailWindow_split
#check A382837Density.tally_dvd
#print axioms A382837Density.tally_dvd
#check A382837Density.freq_dvd_le
#print axioms A382837Density.freq_dvd_le
#check A382837Density.prime_reciprocal_squares_le
#print axioms A382837Density.prime_reciprocal_squares_le
#check A382837Density.weightedMean_window_le
#print axioms A382837Density.weightedMean_window_le
#check A382837Density.weightedMean_primeTail_le
#print axioms A382837Density.weightedMean_primeTail_le
#check A382837Density.dvd_periodic
#print axioms A382837Density.dvd_periodic
#check A382837Density.periodMean_dvd
#print axioms A382837Density.periodMean_dvd
#check A382837Density.tendsto_weightedMean_window
#print axioms A382837Density.tendsto_weightedMean_window
#check A382837Density.eventually_weightedMean_primeTail_le
#print axioms A382837Density.eventually_weightedMean_primeTail_le
#check A382837Density.weightedMean_const
#print axioms A382837Density.weightedMean_const
#check A382837Density.weightedMarkov
#print axioms A382837Density.weightedMarkov
#check A382837Density.eventually_freq_conditional_tail_bad_le
#print axioms A382837Density.eventually_freq_conditional_tail_bad_le
#check A382837Density.primeFactorWeight
#print axioms A382837Density.primeFactorWeight
#check A382837Density.totientCutoff
#print axioms A382837Density.totientCutoff
#check A382837Density.totientRatio_eq_primeFactorWeight
#print axioms A382837Density.totientRatio_eq_primeFactorWeight
#check A382837Density.primeFactorWeight_bounds
#print axioms A382837Density.primeFactorWeight_bounds
#check A382837Density.totientCutoff_eq_filter
#print axioms A382837Density.totientCutoff_eq_filter
#check A382837Density.primeTail_eq_filter
#print axioms A382837Density.primeTail_eq_filter
#check A382837Density.totientCutoff_sub_ratio_bounds
#print axioms A382837Density.totientCutoff_sub_ratio_bounds
#check A382837Density.totientCutoff_congr
#print axioms A382837Density.totientCutoff_congr
#check A382837Density.totientCutoff_periodic
#print axioms A382837Density.totientCutoff_periodic
#check A382837Density.totientCutoff_eq_ratio_of_supported
#print axioms A382837Density.totientCutoff_eq_ratio_of_supported
#check A382837Density.deficitCutoff
#print axioms A382837Density.deficitCutoff
#check A382837Density.deficitCutoff_congr
#print axioms A382837Density.deficitCutoff_congr
#check A382837Density.deficitCutoff_periodic
#print axioms A382837Density.deficitCutoff_periodic
#check A382837Density.deficitCutoff_error
#print axioms A382837Density.deficitCutoff_error
#check A382837Density.deficit_model_error
#print axioms A382837Density.deficit_model_error
#check A382837Density.deficitCutoff_bad_freq_le
#print axioms A382837Density.deficitCutoff_bad_freq_le
#check A382837Density.normalized_minFac_lower
#print axioms A382837Density.normalized_minFac_lower
#check A382837Density.totientRatio_le_two_factors
#print axioms A382837Density.totientRatio_le_two_factors
#check A382837Density.twoPrimeCoefficient
#print axioms A382837Density.twoPrimeCoefficient
#check A382837Density.twoPrimeDeficitGap
#print axioms A382837Density.twoPrimeDeficitGap
#check A382837Density.reciprocalMass_multiple_tail_le
#print axioms A382837Density.reciprocalMass_multiple_tail_le
#check A382837Density.exists_shell_with_multiplier
#print axioms A382837Density.exists_shell_with_multiplier
#check A382837Density.selectedShellAt
#print axioms A382837Density.selectedShellAt
#check A382837Density.armWeightAt
#print axioms A382837Density.armWeightAt
#check A382837Density.tendsto_selectedShellAt_cell
#print axioms A382837Density.tendsto_selectedShellAt_cell
#check A382837Density.half_weight_le_armWeightAt
#print axioms A382837Density.half_weight_le_armWeightAt
#check A382837Density.selectedCellPeriod
#print axioms A382837Density.selectedCellPeriod
#check A382837Density.selectedCellPeriod_pos
#print axioms A382837Density.selectedCellPeriod_pos
#check A382837Density.selectedCellPeriod_coprime
#print axioms A382837Density.selectedCellPeriod_coprime
#check A382837Density.selectedShellAt_cell_periodic
#print axioms A382837Density.selectedShellAt_cell_periodic
#check A382837Density.emptyShellWeight_le_exp_neg_mass
#print axioms A382837Density.emptyShellWeight_le_exp_neg_mass
#check A382837Density.exists_block_small_avoidance
#print axioms A382837Density.exists_block_small_avoidance
#check A382837Density.exists_two_blocks_small_avoidance
#print axioms A382837Density.exists_two_blocks_small_avoidance
#check A382837Density.two_primes_of_blocks
#print axioms A382837Density.two_primes_of_blocks
#check A382837Density.squareIndex
#print axioms A382837Density.squareIndex
#check A382837Density.squareLevel
#print axioms A382837Density.squareLevel
#check A382837Density.squareRadius
#print axioms A382837Density.squareRadius
#check A382837Density.squareBand
#print axioms A382837Density.squareBand
#check A382837Density.squareBandMean
#print axioms A382837Density.squareBandMean
#check A382837Density.squareBad
#print axioms A382837Density.squareBad
#check A382837Density.squareIndex_pos
#print axioms A382837Density.squareIndex_pos
#check A382837Density.squareRadius_pos
#print axioms A382837Density.squareRadius_pos
#check A382837Density.eventually_squareRadius_lt
#print axioms A382837Density.eventually_squareRadius_lt
#check A382837Density.squareBad_freq_le
#print axioms A382837Density.squareBad_freq_le
#check A382837Density.squareBand_tendsto
#print axioms A382837Density.squareBand_tendsto
#check A382837Density.squareBand_inner
#print axioms A382837Density.squareBand_inner
#check A382837Density.squareBand_outer
#print axioms A382837Density.squareBand_outer
#check A382837Density.RemovesMass
#print axioms A382837Density.RemovesMass
#check A382837Density.removesMass_of_selected_family
#print axioms A382837Density.removesMass_of_selected_family
#check A382837Density.smallAt_of_deficit_removal
#print axioms A382837Density.smallAt_of_deficit_removal
#check A382837Density.deficit_periodicApproxInDensity
#print axioms A382837Density.deficit_periodicApproxInDensity
#check A382837Density.densityExists_of_deficit_removal
#print axioms A382837Density.densityExists_of_deficit_removal
#check A382837Density.deficitArmGap
#print axioms A382837Density.deficitArmGap
#check A382837Density.deficitArmGap_pos
#print axioms A382837Density.deficitArmGap_pos
#check A382837Density.deficit_bad_fraction
#print axioms A382837Density.deficit_bad_fraction
#check A382837Density.choose_deficit_arm
#print axioms A382837Density.choose_deficit_arm
#check A382837Density.hasTwoPrimes
#print axioms A382837Density.hasTwoPrimes
#check A382837Density.deficitGood
#print axioms A382837Density.deficitGood
#check A382837Density.mem_deficitGood
#print axioms A382837Density.mem_deficitGood
#check A382837Density.deficitGood_disjoint
#print axioms A382837Density.deficitGood_disjoint
#check A382837Density.squareBand_smoothPart
#print axioms A382837Density.squareBand_smoothPart
#check A382837Density.deficit_cell_subset
#print axioms A382837Density.deficit_cell_subset
#check A382837Density.sum_deficitGoodMeans_ge
#print axioms A382837Density.sum_deficitGoodMeans_ge
#check A382837Density.eventually_sum_upper
#print axioms A382837Density.eventually_sum_upper
#check A382837Density.eventually_selectedUnion_bad_le_half
#print axioms A382837Density.eventually_selectedUnion_bad_le_half
#check A382837Density.deficit_factorial_eight_lower
#print axioms A382837Density.deficit_factorial_eight_lower
#check A382837Density.member_of_factorial_eight_dvd
#print axioms A382837Density.member_of_factorial_eight_dvd
#check A382837Density.density_lower_bound_of_tendsto
#print axioms A382837Density.density_lower_bound_of_tendsto
#check A382837Density.positive_density_of_exists
#print axioms A382837Density.positive_density_of_exists
#check A382837Density.deficit_removesMass
#print axioms A382837Density.deficit_removesMass
#check A382837Density.density_exists
#print axioms A382837Density.density_exists
#check A382837Density.positive_density_exists
#print axioms A382837Density.positive_density_exists

example : A071324.MedianConjecture := A071324.median
example : A382837Density.DensityExists := A382837Density.density_exists
example : ∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d) := A382837Density.positive_density_exists
