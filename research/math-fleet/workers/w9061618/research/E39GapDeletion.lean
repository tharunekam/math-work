module
prelude
public import E39WeightedDeletion
import all E39WeightedDeletion

public section

namespace E39GapDeletion
open E39WeightedDeletion

/-- If each active height gains g binary places, the loss from summing
earlier heights is at most a factor 2^g/(2^g-1) of the final per-height
bound. The finite inequality clears the denominator over natural numbers. -/
theorem geometric_gap (charge bits : Nat → Nat) (first cap K gap : Nat)
    (zero : ∀ k < first, charge k = 0)
    (bounded : ∀ k ≤ K, charge k ≤ cap * 2^(bits k))
    (grow : ∀ k, first ≤ k → bits k + gap ≤ bits (k+1)) :
    (2^gap-1) * chargeSum charge (K+1) + cap ≤ cap * 2^(bits K+gap) := by
  let A : Nat := 2^gap
  have pos : 0 < A := Nat.pow_pos (by decide : 0 < 2)
  have split (n : Nat) : (A-1)*n + n = A*n := by
    calc
      (A-1)*n + n = ((A-1)+1)*n := by rw [Nat.add_mul,Nat.one_mul]
      _ = A*n := by congr 1; omega
  have cap_le (k : Nat) : cap ≤ cap * 2^(bits k) := by
    calc cap = cap*1 := (Nat.mul_one _).symm
         _ ≤ cap * 2^(bits k) := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
  have product (k : Nat) : cap * 2^(bits k+gap) = A * (cap * 2^(bits k)) := by
    simp only [A,Nat.pow_add,Nat.mul_comm,Nat.mul_left_comm]
  have before : ∀ n ≤ first, chargeSum charge n = 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro h; rw [chargeSum,ih (by omega),zero n (by omega)]
  induction K with
  | zero =>
    change (A-1)*(0+charge 0)+cap ≤ _
    rw [Nat.zero_add, product, ← split]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (bounded 0 (Nat.le_refl 0))) (cap_le 0)
  | succ k ih =>
    have current := bounded (k+1) (Nat.le_refl _)
    change (A-1)*(chargeSum charge (k+1)+charge (k+1))+cap ≤ _
    rw [Nat.mul_add, Nat.add_right_comm, product, ← split]
    cases Nat.lt_or_ge k first with
    | inr active =>
      have previous := ih (fun j hj => bounded j (Nat.le_trans hj (Nat.le_succ _)))
      have room := Nat.mul_le_mul_left cap
        (Nat.pow_le_pow_right (by decide : 0 < 2) (grow k active))
      calc
        _ ≤ cap*2^(bits (k+1)) + (A-1)*(cap*2^(bits (k+1))) :=
          Nat.add_le_add (Nat.le_trans previous room) (Nat.mul_le_mul_left _ current)
        _ = _ := Nat.add_comm _ _
    | inl below =>
      rw [before _ (by omega),Nat.mul_zero,Nat.zero_add,Nat.add_comm cap]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ current) (cap_le _)

end E39GapDeletion
#print axioms E39GapDeletion.geometric_gap
