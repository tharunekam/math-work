import ResidualTable
import ResidualCofactor

namespace ResidualBound

set_option exponentiation.threshold 1572864

/-- At level 18, even after removing an arbitrary power of 53 from the
odd part of the seed successor, its remaining factor exceeds 257. -/
theorem exceeds257 {q c s : Nat} (hq : 1 < q) (seed : q ∣ 53^786432+1)
    (res : q % 524288 = 1) (form : q+1 = 2*c*53^s) : 257 < c := by
  apply Nat.lt_of_not_ge
  intro bound
  have rc := ResidualCofactor.mod_four res form
  have table := ResidualTable.entry bound rc
  change Nat.gcd (53^786432+1) ((2*c)^1572864-1) = 1 at table
  exact ResidualCofactor.excluded_by_gcd hq seed table form

end ResidualBound
