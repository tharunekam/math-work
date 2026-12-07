prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77AllTrace

private theorem block_scale (a b t : Nat) (five : 5≤t) (step : a≤b) (base : 8*a^5≤b^5) :
    8*a^t≤b^t := by
  have h := Nat.mul_le_mul base (Nat.pow_le_pow_left step (t-5))
  rw [Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,show 5+(t-5)=t by omega] at h
  exact h

/-- A single exponential certificate covers every quotient t≥5 and
every nonnegative residue s, without rounding errors in the tilt. -/
theorem combined_blocks (t s : Nat) (five : 5≤t) :
    8*26^(52*t+2*s)≤2^(25*t+s)*24^(48*t+2*s) := by
  have blocks := block_scale (26^52) (2^25*24^48) t five (by decide) (by decide)
  have tail := Nat.pow_le_pow_left (show 26^2≤2*24^2 by decide) s
  calc
    _ = (8*(26^52)^t)*(26^2)^s := by rw [Nat.pow_add,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_assoc]
    _ ≤ (2^25*24^48)^t*(2*24^2)^s := Nat.mul_le_mul blocks tail
    _ = _ := by
      rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.pow_add 2,Nat.pow_add 24]
      ac_rfl

/-- For k≥125 the product of the two true tilted witnesses fits under
the Erdős first-moment scale. The powers of 25 cancel exactly. -/
theorem cost_after_five_blocks (k A B : Nat) (large : 125≤k)
    (first : A*24^(k-k/25)≤25^k) (second : B*25^k≤26^(k+k/25)) :
    A*B≤2^((k-2)/2) := by
  let t := k/25
  let s := k%25
  have ksplit : k=25*t+s := by dsimp [t,s]; omega
  have enough : 5≤t := by dsimp [t]; omega
  have both : (A*B)*24^(k-t)≤26^(k+t) := by
    calc
      _ = B*(A*24^(k-t)) := by ac_rfl
      _ ≤ B*25^k := Nat.mul_le_mul_left B first
      _ ≤ _ := second
  have squared := Nat.pow_le_pow_left both 2
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at squared
  have scale := combined_blocks t s enough
  rw [←show (k+t)*2=52*t+2*s by omega,←show (k-t)*2=48*t+2*s by omega,
    ←ksplit] at scale
  have scaled : (8*(A*B)^2)*24^((k-t)*2)≤2^k*24^((k-t)*2) := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 8 squared) scale
  have stripped := Nat.le_of_mul_le_mul_right scaled (Nat.pow_pos (by decide : 0<24))
  let h := (k-2)/2
  have relaxed := Nat.le_trans stripped (Nat.pow_le_pow_right (by decide : 0<2)
    (show k≤h*2+3 by dsimp [h]; omega))
  rw [Nat.pow_add, Nat.mul_comm (2^(h*2)) (2^3),Nat.pow_mul] at relaxed
  have last : (A*B)^2≤(2^h)^2 := Nat.le_of_mul_le_mul_left relaxed (by decide)
  apply Nat.le_of_not_gt
  intro contrary
  have strict := Nat.mul_self_lt_mul_self contrary
  simpa only [Nat.pow_two] using (Nat.not_le_of_gt strict) (by simpa only [Nat.pow_two] using last)

end Erdos77AllTrace

#print axioms Erdos77AllTrace.combined_blocks
#print axioms Erdos77AllTrace.cost_after_five_blocks
