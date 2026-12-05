prelude
import Init.Data.Nat.Basic
import Init.Tactics

namespace W24.RankThree

/-- At orders at least five the single nearest pole dominates the three-zero bound. -/
theorem nearest_pole (q : Nat) : 3 * 12 ^ (q + 5) < 15 ^ (q + 5) := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 12)
    rw [Nat.mul_assoc] at h
    exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left (15 ^ (q + 5)) (by decide : 12 ≤ 15))

/-- Clearing the common denominator gives the rank-three pole/zero power bound. -/
theorem pole_power_dominates (p : Nat) :
    3 * 12^p < 15^p + 2 * 10^p + 3 * 5^p := by
  cases p with
  | zero => decide
  | succ p =>
    cases p with
    | zero => decide
    | succ p =>
      cases p with
      | zero => decide
      | succ p =>
        cases p with
        | zero => decide
        | succ p =>
          cases p with
          | zero => decide
          | succ q =>
            exact Nat.lt_of_lt_of_le (nearest_pole q)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

#print axioms nearest_pole
#print axioms pole_power_dominates
end W24.RankThree
