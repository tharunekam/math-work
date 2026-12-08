prelude
import WitegBalance
import WitegSlabJump

namespace WitegBalanceJump
open WitegForest WitegBalance

/-- A jump from an even cutoff at least two stays even. The sole odd
dyadic value, 2^0, is below the previous cutoff. -/
theorem even_cutoff {L x y : Nat} (lo : 2 ≤ L) (even : L%2=0) :
    WitegSlabJump.jump L x y % 2 = 0 := by
  unfold WitegSlabJump.jump
  generalize (x / (y-x) + 1).log2 = k
  cases k with
  | zero =>
    rw [Nat.pow_zero,Nat.max_eq_left (by omega)]
    exact even
  | succ k =>
    rw [Nat.pow_succ]
    rcases Nat.le_total (2^k*2) L with h | h
    · rw [Nat.max_eq_left h]; exact even
    · rw [Nat.max_eq_right h]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)

/-- The dispatcher's exact cross-products determine the jump. Its new lower
cutoff holds simultaneously for every remaining donor in the balanced state. -/
theorem covers {r : Fraction} {pending : List Nat} {m d a b L : Nat}
    (h : Balanced r pending m d a b) (strict : d < m) (targetPos : 0 < a)
    (lower : ∀ p ∈ pending, L ≤ p) :
    ∀ p ∈ pending, WitegSlabJump.jump L (r.num*b) (r.den*a) ≤ p := by
  have ppos := List.prod_pos_iff_forall_pos_nat.mpr h.positive
  have right := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos targetPos h.denominator) ppos) h.ratio.stored_pos
  have ratioPos : 0 < r.num := by
    by_cases e : r.num = 0
    · have eq := h.ratio.cross
      rw [e,Nat.zero_mul] at eq
      omega
    · exact Nat.pos_of_ne_zero e
  apply WitegSlabJump.covers_remaining (Nat.mul_pos ratioPos h.targetDenominator) strict h.positive lower
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using WitegBalance.cross h

#print axioms even_cutoff
#print axioms covers
end WitegBalanceJump
