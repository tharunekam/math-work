import CubicInverseCore
import OriginalTranslateAveraging
import OriginalCyclicGridBasics

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- A complete partition of the original empirical balanced indicator has
one half of its total absolute discrepancy on positive discrepancies. -/
theorem positive_half_total_discrepancy {I : Type*} (T : Finset I) (v : I → ℝ)
    (balanced : ∑ i ∈ T,v i=0) :
    ∑ i ∈ T,|v i|=2*∑ i ∈ T,max (v i) 0 := by
  have split (x : ℝ) : |x|=2*max x 0-x := by
    by_cases h : 0≤x
    · rw [abs_of_nonneg h, max_eq_left h];ring
    · have hn : x≤0 := le_of_not_ge h
      rw [abs_of_nonpos hn,max_eq_right hn];ring
  simp_rw [split]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,balanced,sub_zero]

end E138Regularity.Higher
