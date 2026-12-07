prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace FourPointLines.CurveCover

/-- Numerical aggregation of the proper-collinear-triple bound over blocks.
The incidence theorem and the geometric assignment of triples supply the
two counting assumptions. The sixth power keeps the estimate integral. -/
theorem aggregate {n k b s t m c : Nat} (positive : 0 < k)
    (size : s * k ≤ 2 * n) (count : t ≤ (b * k) ^ 3 * m)
    (perBlock : m ^ 6 ≤ c ^ 6 * s ^ 11) :
    t ^ 6 ≤ b ^ 18 * c ^ 6 * 2 ^ 11 * k ^ 7 * n ^ 11 := by
  have power : t ^ 6 ≤ b ^ 18 * k ^ 18 * m ^ 6 := by
    have h := Nat.pow_le_pow_left count 6
    simpa only [Nat.mul_pow, ← Nat.pow_mul] using h
  have mixed : s ^ 11 * k ^ 11 ≤ 2 ^ 11 * n ^ 11 := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left size 11
  have eq18 : k ^ 18 = k ^ 7 * k ^ 11 := by rw [← Nat.pow_add]
  apply Nat.le_of_mul_le_mul_right (c := k ^ 11) _ (Nat.pow_pos positive)
  calc
    t ^ 6 * k ^ 11 ≤ (b ^ 18 * k ^ 18 * (c ^ 6 * s ^ 11)) * k ^ 11 :=
      Nat.mul_le_mul_right _ (Nat.le_trans power (Nat.mul_le_mul_left _ perBlock))
    _ = (b ^ 18 * c ^ 6 * k ^ 18) * (s ^ 11 * k ^ 11) := by ac_rfl
    _ ≤ (b ^ 18 * c ^ 6 * k ^ 18) * (2 ^ 11 * n ^ 11) :=
      Nat.mul_le_mul_left _ mixed
    _ = (b ^ 18 * c ^ 6 * 2 ^ 11 * k ^ 7 * n ^ 11) * k ^ 11 := by
      rw [eq18]
      ac_rfl

/-- Positive density in the surviving four-lines forces many covering curves.
Here q is the reciprocal of a density lower bound, rounded up. -/
theorem cover_lower_bound {n k t a q : Nat} (positive : 0 < n)
    (density : n ^ 2 ≤ q * t) (incidence : t ^ 6 ≤ a * k ^ 7 * n ^ 11) :
    n ≤ q ^ 6 * a * k ^ 7 := by
  have lhs : n ^ 12 ≤ q ^ 6 * t ^ 6 := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul] using Nat.pow_le_pow_left density 6
  apply Nat.le_of_mul_le_mul_right (c := n ^ 11) _ (Nat.pow_pos positive)
  calc
    n * n ^ 11 = n ^ 12 := (Nat.mul_comm _ _).trans (Nat.pow_succ n 11).symm
    _ ≤ q ^ 6 * t ^ 6 := lhs
    _ ≤ q ^ 6 * (a * k ^ 7 * n ^ 11) := Nat.mul_le_mul_left _ incidence
    _ = q ^ 6 * a * k ^ 7 * n ^ 11 := by ac_rfl

#print axioms aggregate
#print axioms cover_lower_bound

end FourPointLines.CurveCover
