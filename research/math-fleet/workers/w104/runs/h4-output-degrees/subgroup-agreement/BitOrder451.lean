import BinaryResidues

namespace A401119.BinarySubgroupCertificates
open Lean.Grind A401119.BinaryResidues
variable {K : Type} [Field K] [IsCharP K 2]

private def coeffs : List Bool := [false, false, true, false, true, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true]
private def one : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

/-- The lower binary coefficients of the monic defining polynomial are 0x288a1. -/
theorem group451_relations (x : K) (hx : x^20=eval x coeffs) :
    x^451=1 ∧ 1+x^5=x^62+x^431 ∧ 1+x^5=x^119+x^246 ∧ 1+x^5=x^165+x^324 ∧ 1+x^5=x^251+x^411 := by
  have hlen : one.length=coeffs.length := by decide
  have hone : eval x one=1 := by simp [one, eval, Semiring.pow_zero] <;> grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact power_eq_one x coeffs one hlen hx hone 451 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 5 62 431 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 5 119 246 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 5 165 324 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 5 251 411 (by decide)

#print axioms group451_relations
end A401119.BinarySubgroupCertificates
