prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas

namespace A401119.SubgroupAgreement
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

def p89 (x : K) : K := (1+x+x^2+x^3+x^5+x^6+x^7+x^8+x^11)

/-- Three pairs of powers of an order-89 root have the same nonzero sum.
    The quotient identities are over the binary prime field. -/
theorem order89_relations (x : K) (hx : p89 x=0) :
    x^89=1 ∧ 1+x^3=x^9+x^62 ∧ 1+x^3=x^43+x^74 := by
  have q0 : x^89+1 = p89 x*(1+x+x^4+x^6+x^8+x^12+x^13+x^19+x^20+x^21+x^22+x^25+x^27+x^28+x^30+x^33+x^34+x^35+x^37+x^38+x^39+x^43+x^44+x^46+x^47+x^49+x^50+x^51+x^54+x^55+x^56+x^57+x^62+x^64+x^67+x^68+x^73+x^74+x^75+x^78) := by
    unfold p89
    grind
  rw [hx] at q0
  have q1 : 1+x^3+x^9+x^62 = p89 x*(1+x+x^3+x^6+x^7+x^8+x^10+x^11+x^12+x^16+x^17+x^19+x^20+x^22+x^23+x^24+x^27+x^28+x^29+x^30+x^35+x^37+x^40+x^41+x^46+x^47+x^48+x^51) := by
    unfold p89
    grind
  rw [hx] at q1
  have q2 : 1+x^3+x^43+x^74 = p89 x*(1+x+x^3+x^6+x^7+x^8+x^9+x^11+x^12+x^13+x^15+x^16+x^19+x^20+x^21+x^23+x^24+x^27+x^31+x^34+x^35+x^36+x^39+x^40+x^41+x^42+x^47+x^49+x^52+x^53+x^58+x^59+x^60+x^63) := by
    unfold p89
    grind
  rw [hx] at q2
  refine ⟨?_, ?_, ?_⟩ <;> grind

#print axioms order89_relations
end A401119.SubgroupAgreement
