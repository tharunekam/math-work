import Mathlib
namespace MathFleet.W104.TorusMixedSign

/-- The mixed-sign trace-pair square identity, independent of field realization.
The geometric existence argument is not contained in this candidate. -/
theorem mixed_square {K : Type*} [CommRing K] (a ai b bi : K)
    (ha : a * ai = 1) (hb : b * bi = 1) (h2 : (2 : K) = 0) :
    (a*b + ai*bi) * (a*bi + ai*b) = (a+ai+b+bi)^2 := by
  calc
    _ = (a^2+ai^2)*(b*bi)+(b^2+bi^2)*(a*ai) := by ring
    _ = a^2+ai^2+b^2+bi^2 := by rw [ha,hb]; ring
    _ = (a+ai+b+bi)^2 := by
      symm
      calc
        _ = a^2+ai^2+b^2+bi^2 + 2*(a*ai+a*b+a*bi+ai*b+ai*bi+b*bi) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
#print axioms mixed_square

/-- Closed arithmetic example of the sufficient geometric threshold.
The positive count is a consequence of Hasse-Weil in the ordinary proof, not this lemma. -/
theorem index_three_degree_twelve :
    (2^12+1 : Nat)^2 > 4*(2*3-1)^2*2^12 := by decide
#print axioms index_three_degree_twelve

end MathFleet.W104.TorusMixedSign
