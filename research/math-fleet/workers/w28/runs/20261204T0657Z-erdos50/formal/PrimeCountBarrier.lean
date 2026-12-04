import Std

/-! Finite prefix growth for the rational-center prime-count obstruction. -/

namespace MathFleet.W28

/-- The exponent in the iterated bound `x (i+1) ≤ A * (x i)^d`. -/
def prefixExponent (d : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => prefixExponent d i * d + 1

/-- Once a prefix reaches `threshold`, later terms may behave arbitrarily. At every index,
    either the current term or the threshold satisfies the iterated upper bound. -/
theorem prefix_growth_until_crossing {A d threshold : Nat} {x : Nat → Nat}
    (hA : 0 < A) (hd : 0 < d) (hzero : x 0 ≤ 1) (k : Nat)
    (hstep : ∀ i, i < k → x i < threshold → x (i + 1) ≤ A * (x i) ^ d) :
    min threshold (x k) ≤ A ^ prefixExponent d k := by
  induction k with
  | zero => exact Nat.le_trans (Nat.min_le_right _ _) (by simpa [prefixExponent] using hzero)
  | succ k ih =>
    have earlier := ih (fun i hi => hstep i (by omega))
    have increasing : prefixExponent d k ≤ prefixExponent d (k + 1) := by
      have h := Nat.mul_le_mul_left (prefixExponent d k) hd
      simp only [Nat.mul_one] at h
      simp only [prefixExponent]
      omega
    by_cases crossed : threshold ≤ x k
    · rw [Nat.min_eq_left crossed] at earlier
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans earlier (Nat.pow_le_pow_right hA increasing))
    · have below : x k < threshold := by omega
      rw [Nat.min_eq_right (Nat.le_of_lt below)] at earlier
      calc
        min threshold (x (k + 1)) ≤ x (k + 1) := Nat.min_le_right _ _
        _ ≤ A * (x k) ^ d := hstep k (by omega) below
        _ ≤ A * (A ^ prefixExponent d k) ^ d := Nat.mul_le_mul_left A (Nat.pow_le_pow_left earlier d)
        _ = A ^ prefixExponent d (k + 1) := by rw [prefixExponent, Nat.pow_add_one', Nat.pow_mul]

/-- For a quadratic prefix recurrence the iterated exponent is `2^k - 1`. -/
theorem prefixExponent_two (k : Nat) : prefixExponent 2 k = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixExponent, ih, Nat.pow_succ]
    have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega

/-- In particular, the first crossing by a denominator prefix obeying
    `Q_(j+1) ≤ (2bk) Q_j²` gives the exact `2^k - 1` exponent from the prime-count barrier.
    The natural threshold can be chosen as the ceiling of the real crossing threshold. -/
theorem quadratic_prefix_crossing {b k threshold : Nat} {Q : Nat → Nat}
    (hb : 0 < b) (hk : 0 < k) (hzero : Q 0 = 1) (hit : threshold ≤ Q k)
    (step : ∀ j, j < k → Q j < threshold → Q (j + 1) ≤ (2 * b * k) * (Q j) ^ 2) :
    threshold ≤ (2 * b * k) ^ (2 ^ k - 1) := by
  have bound := prefix_growth_until_crossing (A := 2 * b * k) (d := 2)
    (Nat.mul_pos (Nat.mul_pos (by decide) hb) hk) (by decide) (Nat.le_of_eq hzero) k step
  simpa only [Nat.min_eq_left hit, prefixExponent_two] using bound

end MathFleet.W28
