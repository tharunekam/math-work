module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Lemmas
public import Init.Omega

public section
namespace E39WeightedDeletion

def chargeSum (charge : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => chargeSum charge k + charge k

/-- Sum actual per-height charges at their own bit lengths. If the deletion
exponent gains one bit per active height, only one factor for the number of
smaller heights survives, independently of the number of larger heights. -/
theorem geometric (charge bits : Nat → Nat) (first cap K : Nat)
    (zero : ∀ k < first, charge k = 0)
    (bounded : ∀ k ≤ K, charge k ≤ cap * 2^(bits k))
    (grow : ∀ k, first ≤ k → bits k + 1 ≤ bits (k+1)) :
    chargeSum charge (K+1) + cap ≤ cap * 2^(bits K+1) := by
  have before : ∀ n ≤ first, chargeSum charge n = 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro stop
      rw [chargeSum,ih (by omega),zero n (by omega)]
  induction K with
  | zero =>
    have start := bounded 0 (Nat.le_refl _)
    have room := Nat.mul_le_mul_left cap (Nat.one_le_pow (bits 0) 2 (by decide))
    simp only [Nat.mul_one] at room
    simp only [chargeSum,Nat.zero_add,Nat.pow_succ,←Nat.mul_assoc]
    omega
  | succ k ih =>
    have current := bounded (k+1) (Nat.le_refl _)
    have scale := Nat.mul_le_mul_left cap (Nat.one_le_pow (bits (k+1)) 2 (by decide))
    simp only [Nat.mul_one] at scale
    change chargeSum charge (k+1) + charge (k+1) + cap ≤ _
    rw [Nat.pow_succ,←Nat.mul_assoc]
    cases Nat.lt_or_ge k first with
    | inr active =>
      have previous := ih (fun j hj => bounded j (Nat.le_trans hj (Nat.le_succ _)))
      have gap := Nat.mul_le_mul_left cap
        (Nat.pow_le_pow_right (by decide : 0 < 2) (grow k active))
      rw [Nat.add_right_comm,Nat.mul_two]
      exact Nat.add_le_add (Nat.le_trans previous gap) current
    | inl below =>
      rw [before _ (by omega)]
      omega

theorem actual_size {α : Type} (row : Nat → List α) (n : Nat) :
    ((List.range n).flatMap row).length = chargeSum (fun k => (row k).length) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,chargeSum]
    simp

end E39WeightedDeletion
#print axioms E39WeightedDeletion.geometric
#print axioms E39WeightedDeletion.actual_size
