import RamseyPaleyHashFour
import RamseyPaleyPerfectHashExistence

namespace Erdos77PaleyIndexed

open Erdos77PaleyPerfectHash

/-- For each n≥324, these genuinely distinct 2n-coordinate words on the actual
Paley outsiders have list size at most four against every original row product. -/
theorem actual_four_list (n : Nat) (hn : 324≤n) :
    FourPacking n (hashRows n*5^n) ∧ 1005^n ≤ 2*(hashRows n*5^n)*200^n :=
  four_list_of_supply hn (perfect_exists _ _ (sample_count_small (by omega)))

end Erdos77PaleyIndexed
#print axioms Erdos77PaleyIndexed.actual_four_list
