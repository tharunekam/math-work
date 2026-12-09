prelude
import Init.Grind
import Init.Tactics

namespace Erdos132.KiteBudget

/-- Arithmetic at the no-kite extremum. Here p is the number of all but
one colors, m is the multiplicity of the distinguished color and q is
the directed edge mass of the other colors. -/
theorem impossible {n p m q : Int} (big : 5 ≤ n) (mpos : 1 ≤ m)
    (split : q + 2*m = n*(n-1)) (frequent : 2*(n+1)*p ≤ q)
    (strictBudget : n*(n-1) < 2*n*(p+1))
    (otherBudget : 2*q ≤ n*(n-1)+2*n*p) : False := by
  have positive : 0 ≤ n := by omega
  have successor : 0 ≤ n+1 := by omega
  have upper : n ≤ 2*(p+1) := by
    cases Classical.em (n ≤ 2*(p+1)) with
    | inl h => exact h
    | inr h =>
      have e : 2*(p+1) ≤ n-1 := by omega
      have a := Int.mul_le_mul_of_nonneg_left e positive
      grind
  have lower : 2*(p+1) ≤ n := by
    cases Classical.em (2*(p+1) ≤ n) with
    | inl h => exact h
    | inr h =>
      have e : n-1 ≤ 2*p := by omega
      have a := Int.mul_le_mul_of_nonneg_left e successor
      grind
  have exactSize : n = 2*(p+1) := by omega
  subst n
  grind

#print axioms impossible
end Erdos132.KiteBudget
