import BinaryResidues

namespace A401119.BinarySubgroupCertificates
open Lean.Grind A401119.BinaryResidues
variable {K : Type} [Field K] [IsCharP K 2]

private def coeffs : List Bool := [true, true, true, true, true, true, true, false, false, false, false, true]
private def one : List Bool := [false, false, false, false, false, false, false, false, false, false, false, true]

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

/-- The lower binary coefficients of the monic defining polynomial are 0xfe1. -/
theorem group117_relations (x : K) (hx : x^12=eval x coeffs) :
    x^117=1 ∧ 1+x^1=x^3+x^29 ∧ 1+x^1=x^5+x^13 ∧ 1+x^1=x^14+x^58 ∧ 1+x^1=x^45+x^109 := by
  have hlen : one.length=coeffs.length := by decide
  have hone : eval x one=1 := by simp [one, eval, Semiring.pow_zero] <;> grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact power_eq_one x coeffs one hlen hx hone 117 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 1 3 29 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 1 5 13 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 1 14 58 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 1 45 109 (by decide)

#print axioms group117_relations
end A401119.BinarySubgroupCertificates
