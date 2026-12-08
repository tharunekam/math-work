import ResidualTable
import ResidualCofactor

namespace ResidualFull

set_option exponentiation.threshold 1572864

/-- The 192 additional candidates, from 261 through 1025 in steps of four. -/
def additional : List Nat := (List.range 192).map fun j => 4*(65+j)+1

theorem remaining : additional.all ResidualTable.excludes = true := by decide +kernel

theorem entry {c : Nat} (bound : c ≤ 1025) (res : c % 4 = 1) :
    Nat.gcd ResidualTable.modulus ((2*c)^ResidualTable.exponent-1) = 1 := by
  by_cases small : c ≤ 257
  · exact ResidualTable.entry small res
  · have mem : c ∈ additional := by
      refine List.mem_map.mpr ⟨c/4-65, List.mem_range.mpr (by omega), ?_⟩
      omega
    exact beq_iff_eq.mp ((List.all_eq_true.mp remaining) c mem)

/-- After removing any power of 53 from the odd part of the successor of a
level-18 seed divisor in the dyadic class, its remaining factor exceeds 1025. -/
theorem exceeds1025 {q c s : Nat} (hq : 1 < q) (seed : q ∣ 53^786432+1)
    (res : q % 524288 = 1) (form : q+1 = 2*c*53^s) : 1025 < c := by
  apply Nat.lt_of_not_ge
  intro bound
  have table := entry bound (ResidualCofactor.mod_four res form)
  change Nat.gcd (53^786432+1) ((2*c)^1572864-1) = 1 at table
  exact ResidualCofactor.excluded_by_gcd hq seed table form

end ResidualFull
