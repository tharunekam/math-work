import Std

namespace MathFleet.W28.FirstPassage

/-- If the old ratio is v/n and the new prime is q, the new ratio is
v(q-1)/(nq). An exact test for the first passage of the barrier a/b
ending in the open strip (a/b-H/V,a/b). Positivity of n,b,V is needed
only for the geometric interpretation; the polynomial equivalence is unconditional. -/
theorem rational_crossing_strip (a b n v q H V : Int) :
    (a*n ≤ b*v ∧ b*v*(q-1) < a*n*q ∧
      (a*n*q-b*v*(q-1))*V < H*b*n*q) ↔
    (0 ≤ b*v-a*n ∧ q*(b*v-a*n) < b*v ∧
      V*(b*v) < q*(V*(b*v-a*n)+H*b*n)) := by
  have h₁ : a*n*q-b*v*(q-1) = b*v-q*(b*v-a*n) := by grind
  have h₂ : (b*v-q*(b*v-a*n))*V + q*(V*(b*v-a*n)) = V*(b*v) := by grind
  have h₃ : H*b*n*q + q*(V*(b*v-a*n)) = q*(V*(b*v-a*n)+H*b*n) := by grind
  rw [show (a*n*q-b*v*(q-1))*V = (b*v-q*(b*v-a*n))*V by rw [h₁]]
  omega

/-- When the parent stays at or above the barrier, the overshoot after
multiplication by (q-1)/q is at most a/(bq). -/
theorem overshoot_le (a b n v q : Int) (hq : 1 ≤ q) (parent : a*n ≤ b*v) :
    a*n*q-b*v*(q-1) ≤ a*n := by
  have z := Int.mul_nonneg (show 0 ≤ b*v-a*n by omega) (show 0 ≤ q-1 by omega)
  have e : a*n - (a*n*q-b*v*(q-1)) = (b*v-a*n)*(q-1) := by grind
  omega

end MathFleet.W28.FirstPassage
