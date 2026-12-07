prelude
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace FourPointLines.CurveCover

/-- Aggregate a per-block exponent d/h over ordered triples of blocks.
All sizes and constants are integral. The equation on exponents avoids
subtraction at zero and also allows h, d or r to be zero. -/
theorem aggregate_powers {points blocks perClass blockSize total perTriple constant h d r : Nat}
    (positive : 0 < blocks) (split : 3 * h = r + d)
    (rounding : blockSize * blocks ≤ 2 * points)
    (count : total ≤ (perClass * blocks) ^ 3 * perTriple)
    (perBlock : perTriple ^ h ≤ constant ^ h * blockSize ^ d) :
    total ^ h ≤ perClass ^ (3*h) * constant ^ h * 2 ^ d * blocks ^ r * points ^ d := by
  have power : total ^ h ≤ perClass ^ (3*h) * blocks ^ (3*h) * perTriple ^ h := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul] using Nat.pow_le_pow_left count h
  have mixed : blockSize ^ d * blocks ^ d ≤ 2 ^ d * points ^ d := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left rounding d
  have splitBlocks : blocks ^ (3*h) = blocks ^ r * blocks ^ d := by
    rw [split, Nat.pow_add]
  apply Nat.le_of_mul_le_mul_right (c := blocks ^ d) _ (Nat.pow_pos positive)
  calc
    total ^ h * blocks ^ d ≤
        (perClass ^ (3*h) * blocks ^ (3*h) * (constant ^ h * blockSize ^ d)) * blocks ^ d :=
      Nat.mul_le_mul_right _ (Nat.le_trans power (Nat.mul_le_mul_left _ perBlock))
    _ = (perClass ^ (3*h) * constant ^ h * blocks ^ (3*h)) * (blockSize ^ d * blocks ^ d) := by
      ac_rfl
    _ ≤ (perClass ^ (3*h) * constant ^ h * blocks ^ (3*h)) * (2 ^ d * points ^ d) :=
      Nat.mul_le_mul_left _ mixed
    _ = (perClass ^ (3*h) * constant ^ h * 2 ^ d * blocks ^ r * points ^ d) * blocks ^ d := by
      rw [splitBlocks]
      ac_rfl

/-- Positive quadratic density gives a lower bound on the number of curves. -/
theorem invert_powers {n k t a q h d r g : Nat} (positive : 0 < n)
    (split : 2 * h = g + d) (density : n ^ 2 ≤ q * t)
    (incidence : t ^ h ≤ a * k ^ r * n ^ d) :
    n ^ g ≤ q ^ h * a * k ^ r := by
  have lhs : n ^ (2*h) ≤ q ^ h * t ^ h := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul] using Nat.pow_le_pow_left density h
  apply Nat.le_of_mul_le_mul_right (c := n ^ d) _ (Nat.pow_pos positive)
  calc
    n ^ g * n ^ d = n ^ (2*h) := by rw [split, Nat.pow_add]
    _ ≤ q ^ h * t ^ h := lhs
    _ ≤ q ^ h * (a * k ^ r * n ^ d) := Nat.mul_le_mul_left _ incidence
    _ = q ^ h * a * k ^ r * n ^ d := by ac_rfl

theorem real_curve_inverse {n k t a q : Nat} (positive : 0 < n)
    (density : n ^ 2 ≤ q * t) (incidence : t ^ 7 ≤ a * k ^ 9 * n ^ 12) :
    n ^ 2 ≤ q ^ 7 * a * k ^ 9 :=
  invert_powers positive (by decide) density incidence

#print axioms aggregate_powers
#print axioms invert_powers
#print axioms real_curve_inverse
end FourPointLines.CurveCover
