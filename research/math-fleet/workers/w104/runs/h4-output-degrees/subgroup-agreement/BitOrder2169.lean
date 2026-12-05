import BinaryResidues

namespace A401119.BinarySubgroupCertificates
open Lean.Grind A401119.BinaryResidues
variable {K : Type} [Field K] [IsCharP K 2]

private def coeffs : List Bool := [true, false, false, false, true, false, false, true, true, false, false, true, true, true, true, true, true, false, true, true, false, false, true, true]
private def one : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true]

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

/-- The lower binary coefficients of the monic defining polynomial are 0x899fb3. -/
theorem group2169_relations (x : K) (hx : x^24=eval x coeffs) :
    x^2169=1 ∧ 1+x^37=x^730+x^1008 ∧ 1+x^37=x^768+x^1686 := by
  have hlen : one.length=coeffs.length := by decide
  have hone : eval x one=1 := by simp [one, eval, Semiring.pow_zero] <;> grind
  refine ⟨?_, ?_, ?_⟩
  · exact power_eq_one x coeffs one hlen hx hone 2169 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 37 730 1008 (by decide)
  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 37 768 1686 (by decide)

#print axioms group2169_relations
end A401119.BinarySubgroupCertificates
