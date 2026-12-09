import Repeated41TailWingArithmeticD20
import Repeated41TailRows

/-! Exact primitive quotients at the product index 2657 * 2659. The two
smaller indices land on opposite wings according to their dyadic residues. -/

namespace Repeated41TailMixedCofactorsD20

open Repeated41TailWingArithmeticD20 Repeated41TailRows

set_option exponentiation.threshold 7100000
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def index := 2657 * 2659
def baseLeft := right2657 * left2659
def baseRight := left2657 * right2659
def newLeft := minusWing index / (5*baseLeft)
def newRight := plusWing index / baseRight

theorem divisions : 5 * (baseLeft*newLeft) = minusWing index ∧
    baseRight*newRight = plusWing index := by decide +kernel

theorem primitive_parts : 1 < newLeft ∧ 1 < newRight ∧
    Nat.gcd right2657 left2659 = 1 ∧ Nat.gcd left2657 right2659 = 1 ∧
    Nat.gcd baseLeft newLeft = 1 ∧ Nat.gcd baseRight newRight = 1 := by decide +kernel

/-- The odd original wings have a common prime divisor only if that prime
divides this power of two. -/
theorem cross_wings : plusWing index - minusWing index = 2^3532483 ∧
    minusWing index % 2 = 1 ∧ minusWing index ≤ plusWing index ∧
    minusWing index * plusWing index = 4^index + 1 := by decide +kernel

theorem outside_anchors : anchors.all
    (fun q => decide (newLeft % q ≠ 0 ∧ newRight % q ≠ 0)) = true := by decide +kernel

end Repeated41TailMixedCofactorsD20

#print axioms Repeated41TailMixedCofactorsD20.divisions
#print axioms Repeated41TailMixedCofactorsD20.primitive_parts
#print axioms Repeated41TailMixedCofactorsD20.cross_wings
#print axioms Repeated41TailMixedCofactorsD20.outside_anchors
