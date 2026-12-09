import BinaryHeightMaximum
import Init.Data.Nat.Lemmas

/-! Exact binary marker cost. The radix multiplier for all markers through
height k is at most 2k, independently of the chosen prime moduli. -/
namespace DenseSidon.MixedRadix.BinaryHeight

open HeightTags (marker)

def slots : Nat → Nat
  | 0 => 0
  | k+1 => slots k+(if marker k then 1 else 0)

theorem slots_le (k : Nat) : slots k≤k.log2+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [slots]
    by_cases m : marker k
    · rw [if_pos m]
      by_cases z : k=0
      · subst k; decide
      · have jump : k.log2<(k+1).log2 := (Nat.log2_lt z).mpr (by
          change 2^(k+1).log2=k+1 at m; omega)
        omega
    · rw [if_neg m]
      by_cases z : k=0
      · subst k; decide
      · have weak : k.log2≤(k+1).log2 := (Nat.le_log2 (by omega : k+1≠0)).mpr
          (Nat.le_trans (Nat.log2_self_le z) (Nat.le_succ k))
        omega

theorem marker_cost {k : Nat} (hk : k≠0) : 2^(slots k)≤2*k := by
  have le:=Nat.pow_le_pow_right (by decide : 0<2) (slots_le k)
  have floor:=Nat.log2_self_le hk
  rw [Nat.pow_succ] at le
  omega

theorem capacity_product (q : Nat → Nat) (k : Nat) :
    places (radix q) k=2^k * places q k * 2^(slots k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [places,ih,places,slots]
    by_cases m : marker k
    · simp [radix,m,Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
      change q k * (2^k * ((2*2)*(places q k*2^slots k))) =
        q k * (2*(2*(2^k*(places q k*2^slots k))))
      ac_rfl
    · simp [radix,m,Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem capacity_le {q : Nat → Nat} {k : Nat} (hk : k≠0) :
    places (radix q) k≤2^k * places q k * (2*k) := by
  rw [capacity_product]
  exact Nat.mul_le_mul_left _ (marker_cost hk)

end DenseSidon.MixedRadix.BinaryHeight
#print axioms DenseSidon.MixedRadix.BinaryHeight.capacity_product
#print axioms DenseSidon.MixedRadix.BinaryHeight.capacity_le
