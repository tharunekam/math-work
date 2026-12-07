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

example : A071324.MedianConjecture := A071324.median
