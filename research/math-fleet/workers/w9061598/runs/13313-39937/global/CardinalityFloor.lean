prelude
import Init.Omega
import Init.Data.Nat.Lemmas
/-! Integer consequence of the registered abundance bound for two marked repeated primes. -/
namespace E1052CardFloor

def floor : Nat → Nat
  | 4 => 5815
  | 5 => 7248
  | 6 => 8967
  | 7 => 11068
  | 8 => 13692
  | 9 => 17064
  | 10 => 21557
  | 11 => 27840
  | 12 => 37251
  | 13 => 52899
  | 14 => 84061
  | 15 => 176488
  | 16 => 10977163
  | _ => 0

theorem floor_from_product {k z : Nat} (lo : 4 ≤ k) (hi : k ≤ 16) (pos : k+3 ≤ z)
    (budget : (2097*13314*39938) * (z+1) ≤
      (2101*(13311-k)*(39935-k)) * (z-2-k)) :
    floor k ≤ z := by
  have cases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all only [floor, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] <;> omega

#print axioms floor_from_product
end E1052CardFloor
