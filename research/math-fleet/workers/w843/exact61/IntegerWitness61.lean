prelude
import Init.Data.List.Nat.Range
import Init.Omega

namespace Fleet687.Exact61

def listedPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

def residue : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 5 => 1
  | 7 => 4
  | 11 => 6
  | 13 => 4
  | 17 => 10
  | 19 => 14
  | 23 => 8
  | 29 => 12
  | 31 => 22
  | 37 => 3
  | 41 => 1
  | 43 => 34
  | 47 => 24
  | 53 => 48
  | 59 => 58
  | 61 => 3
  | _ => 0

/-- The explicit assignment covers each integer from 1 through 131. -/
theorem integer_cover_131 :
    ∀ m : Nat, 1 ≤ m → m ≤ 131 → ∃ p ∈ listedPrimes, m % p = residue p % p := by
  have checked : ∀ m ∈ List.range 132, 1 ≤ m →
      ∃ p ∈ listedPrimes, m % p = residue p % p := by decide +kernel
  intro m positive bounded
  exact checked m (List.mem_range.mpr (by omega)) positive

#print axioms integer_cover_131

end Fleet687.Exact61
