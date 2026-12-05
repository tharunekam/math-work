import BinaryResidues

namespace A401119.BinarySubgroupCertificates
open Lean.Grind A401119.BinaryResidues
variable {K : Type} [Field K] [IsCharP K 2]

private def coeffs : List Bool := [false, false, true, true, true, true, false, true, true, true, true]
private def one : List Bool := [false, false, false, false, false, false, false, false, false, false, true]

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

/-- The lower binary coefficients of the monic defining polynomial are 0x1ef. -/
theorem group89_relations (x : K) (hx : x^11=eval x coeffs) :
    x^89=1 ∧ 1+x^3=x^9+x^62 ∧ 1+x^3=x^43+x^74 := by
  have hlen : one.length=coeffs.length := by decide
  have hone : eval x one=1 := by simp [one, eval, Semiring.pow_zero] <;> grind
  refine ⟨?_, ?_, ?_⟩
  · exact power_eq_one x coeffs one hlen hx hone 89 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 3 9 62 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 3 43 74 (by decide)

#print axioms group89_relations
end A401119.BinarySubgroupCertificates
