import WilsonRecordFromPartition
import ExplicitRecordUpper

namespace WilsonUpper
open OMA.S_oeis_a059958

theorem next_two_threshold_intervals :
    567969628457303709 < a 24 ∧ a 24 ≤ 11633946302454493380 ∧
    567969628457303709 < a 25 ∧ a 25 ≤ 63802619805897502530 :=
  ⟨A059958Record.verified_higher_thresholds 24 (by decide), upper_24.1,
   A059958Record.verified_higher_thresholds 25 (by decide), upper_25.1⟩

theorem exact_count_bases_above_table :
    base 24 ≤ 11633946302454493381 ∧ base 25 ≤ 63802619805897502531 :=
  ⟨upper_24.2, upper_25.2⟩

#print axioms next_two_threshold_intervals
#print axioms exact_count_bases_above_table
end WilsonUpper
