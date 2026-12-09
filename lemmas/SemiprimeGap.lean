import Init

/-!
# A square gap for the two prime factors of a generalized Fermat cofactor

The argument applies to arbitrary natural factors of the cofactor.
-/

namespace Repeated257

/-- If twice the product is one more than a square, the other factor cannot
occur in a successor with only twice a square as its multiplier. -/
theorem semiprime_successor_square_gap {p q x z : Nat}
    (hp : 3 ≤ p) (hz : 1 ≤ z) (h : 2 * p * q = x ^ 2 + 1) :
    q + 1 ≠ 2 * p * z ^ 2 := by
  intro hsucc
  have hs : (2 * p * z) ^ 2 = x ^ 2 + 2 * p + 1 := calc
    (2 * p * z) ^ 2 = (2 * p) * (2 * p * z ^ 2) := by
      simp only [Nat.pow_two]
      ac_rfl
    _ = (2 * p) * (q + 1) := by rw [hsucc]
    _ = x ^ 2 + 2 * p + 1 := by rw [Nat.mul_add, Nat.mul_one, h]; omega
  have hxy : x < 2 * p * z := by
    by_cases hle : 2 * p * z ≤ x
    · have hsq := Nat.pow_le_pow_left hle 2
      omega
    · omega
  have hpx : p < x := by
    by_cases hle : x ≤ p
    · have hsq := Nat.pow_le_pow_left hle 2
      have hmin : 2 * p ≤ 2 * p * z := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * p) hz
      have hbig := Nat.pow_le_pow_left hmin 2
      rw [Nat.mul_pow 2 p, show (2 : Nat)^2 = 4 from rfl] at hbig
      have hself : p ≤ p ^ 2 := by simpa only [Nat.pow_two] using Nat.le_mul_self p
      omega
    · omega
  have hnext : (x + 1) ^ 2 ≤ (2 * p * z) ^ 2 := Nat.pow_le_pow_left hxy 2
  have hadd : (x + 1) ^ 2 = x ^ 2 + x + x + 1 := by
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  omega

/-- Squaring the previous dyadic power supplies the square in the gap
theorem, without evaluating the generalized Fermat number. -/
theorem dyadic_cofactor_successor_square_gap {b k p q z : Nat}
    (hp : 3 ≤ p) (hz : 1 ≤ z) (h : 2 * p * q = b ^ (2 ^ (k + 1)) + 1) :
    q + 1 ≠ 2 * p * z ^ 2 := by
  apply semiprime_successor_square_gap (x := b ^ (2 ^ k)) hp hz
  simpa only [Nat.pow_succ 2 k, Nat.pow_mul] using h

private theorem level19_at_base (b p q z : Nat)
    (hp : 3 ≤ p) (hz : 1 ≤ z) (h : 2 * p * q = b ^ (2 ^ 19 : Nat) + 1) :
    q + 1 ≠ 2 * p * z ^ 2 := by
  apply dyadic_cofactor_successor_square_gap (b := b) (k := 18) hp hz
  simpa only [show (18 : Nat) + 1 = 19 from rfl] using h

/-- The level-19 specialization takes the square of the level-18 power. -/
theorem level19_semiprime_successor_square_gap {p q z : Nat}
    (hp : 3 ≤ p) (hz : 1 ≤ z) (h : 2 * p * q = 257 ^ (2 ^ 19 : Nat) + 1) :
    q + 1 ≠ 2 * p * z ^ 2 :=
  level19_at_base 257 p q z hp hz h

end Repeated257
