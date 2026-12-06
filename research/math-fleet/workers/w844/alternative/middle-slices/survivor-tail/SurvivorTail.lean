import Mathlib

/-!
A segment of odd survivors cannot change on the row for p once every integer
in the segment lies strictly between p and p². This applies to the already
sieved mask, whose set bits exclude every divisor from 2 through p − 1.
-/

namespace W844.SurvivorTail

theorem no_factor_between (p n : ℕ) (hp : 0 < p) (hlo : p < n) (hhi : n < p * p)
    (survives : ∀ m < p, 2 ≤ m → ¬m ∣ n) : ¬p ∣ n := by
  rintro ⟨q, hq⟩
  have hq_lt : q < p := (Nat.mul_lt_mul_left hp).mp (by simpa [← hq] using hhi)
  have hq_two : 2 ≤ q := by
    by_contra! small
    interval_cases q <;> simp_all
  exact survives q hq_lt hq_two ⟨p, by simpa [Nat.mul_comm] using hq⟩

/-- A prime clearing step can return the unchanged mask throughout this segment. -/
theorem clear_eq {p A S mask next : ℕ} (hp : 0 < p)
    (before : p < 2 * A + 1) (square : 2 * (A + S) ≤ p * p)
    (mask_bound : mask < 2 ^ S) (next_le : next ≤ mask)
    (survives : ∀ j < S, mask.testBit j = true →
      ∀ m < p, 2 ≤ m → ¬m ∣ (2 * (A + j) + 1))
    (clears : ∀ j < S, next.testBit j =
      (mask.testBit j && decide (¬p ∣ 2 * (A + j) + 1))) :
    next = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < S
  · rw [clears j hj]
    cases hb : mask.testBit j with
    | false => simp
    | true =>
      have keep := no_factor_between p (2 * (A+j) + 1) hp (by omega) (by omega)
        (survives j hj hb)
      simp [keep]
  · have upper : mask < 2 ^ j :=
      mask_bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    rw [Nat.testBit_eq_false_of_lt (next_le.trans_lt upper), Nat.testBit_eq_false_of_lt upper]

end W844.SurvivorTail

#print axioms W844.SurvivorTail.no_factor_between
#print axioms W844.SurvivorTail.clear_eq
