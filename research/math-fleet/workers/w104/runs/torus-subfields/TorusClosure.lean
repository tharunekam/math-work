prelude
import Init.Data.Nat.Lcm
import Init.Tactics

namespace MathFleet.W104.TorusClosure

/-- Restrictions from two half-degrees combine at their least common multiple. -/
theorem lcm_directions {a b j : Nat} (ha : a ∣ j) (hb : b ∣ j) :
    Nat.lcm a b ∣ j := Nat.lcm_dvd ha hb

/-- The four restricted half-degrees exhaust all directions modulo 24871. -/
theorem half_degree_24871 {j : Nat}
    (h7 : 7 ∣ j) (h11 : 11 ∣ j) (h17 : 17 ∣ j) (h19 : 19 ∣ j) :
    24871 ∣ j := by
  have h := lcm_directions (lcm_directions (lcm_directions h7 h11) h17) h19
  exact h

/-- A direction in the canonical range must be zero. -/
theorem only_inverse_direction {j : Nat} (hj : j < 24871)
    (h7 : 7 ∣ j) (h11 : 11 ∣ j) (h17 : 17 ∣ j) (h19 : 19 ∣ j) :
    j = 0 := by
  cases j with
  | zero => rfl
  | succ n =>
    exact False.elim ((Nat.not_le_of_lt hj) (Nat.le_of_dvd (Nat.succ_pos n) (half_degree_24871 h7 h11 h17 h19)))

#print axioms lcm_directions
#print axioms half_degree_24871
#print axioms only_inverse_direction
end MathFleet.W104.TorusClosure
