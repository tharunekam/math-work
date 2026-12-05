prelude
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow
import Init.Omega

namespace A154258.PeriodBound

/-- Odd prime p is represented by its weight h=(p-1)/2, so p=2h+1.
The inequality used here holds for every h, independent of primality. -/
theorem odd_radix_bound (h : Nat) : 2*h+1 ≤ 3^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ]
    omega

private theorem odd_product_bound (hs : List Nat) :
    (hs.map (fun h => 2*h+1)).prod ≤ 3^hs.sum := by
  induction hs with
  | nil => decide
  | cons h hs ih =>
    change (2*h+1) * (hs.map (fun h => 2*h+1)).prod ≤ 3^(h+hs.sum)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (odd_radix_bound h) ih

/-- The integer and the number of representatives in the sharp joint spectrum,
parametrized by the binary exponent and the odd prime-digit weights. -/
def spectrumValue (a : Nat) (hs : List Nat) : Nat :=
  2^a * (hs.map (fun h => 2*h+1)).prod

def spectrumCost (a : Nat) (hs : List Nat) : Nat :=
  a + hs.sum + (if a = 0 then 1 else 0)

/-- Maximizing the explicit spectrum gives the exact finite bound for k+1
representatives. This theorem accepts any nonnegative odd weights. -/
theorem spectrum_maximum (a k : Nat) (hs : List Nat) (within : spectrumCost a hs ≤ k+1) :
    spectrumValue a hs ≤ 2*3^k := by
  have odd := odd_product_bound hs
  cases a with
  | zero =>
    simp only [spectrumCost, Nat.zero_add, if_true] at within
    have small : hs.sum ≤ k := by omega
    have hpow := Nat.pow_le_pow_right (n:=3) (by decide) small
    change 2^0 * _ ≤ _
    rw [Nat.pow_zero,Nat.one_mul]
    omega
  | succ a =>
    simp only [spectrumCost, Nat.succ_ne_zero, if_false, Nat.add_zero] at within
    have small : a + hs.sum ≤ k := by omega
    have apow := Nat.pow_le_pow_left (by decide : 2 ≤ 3) a
    have hpow := Nat.pow_le_pow_right (n:=3) (by decide) small
    have pair := Nat.mul_le_mul apow odd
    rw [← Nat.pow_add] at pair
    change 2^(a+1) * _ ≤ _
    rw [Nat.pow_succ, Nat.mul_comm (2^a) 2,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.le_trans pair hpow)

/-- Locking one extra binary dimension consumes the surplus created by strict
maximality of the deficient subfamily. -/
theorem rank_lock_surplus {count size increment unionRank lockRank : Nat}
    (proper : (count+increment : Int) - unionRank < (count : Int) - size)
    (locked : lockRank ≤ size+1) : increment ≤ unionRank-lockRank := by
  omega

#print axioms odd_radix_bound
#print axioms spectrum_maximum
#print axioms rank_lock_surplus

end A154258.PeriodBound
