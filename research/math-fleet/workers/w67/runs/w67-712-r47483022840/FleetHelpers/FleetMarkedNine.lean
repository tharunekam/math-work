prelude
import Init.Omega

namespace FleetHelpers.MarkedNine

/-- The five induced-subset inequalities after clearing their integer denominators. -/
theorem seventeen (a b c d e f : Nat) (seven : a ≤ 23)
    (mark15 : 36*a+40*b+42*c+42*d+45*e+48*f ≤ 16947)
    (mark16 : 9*a+8*b+7*c+6*d+9*e+8*f ≤ 2997)
    (eleven : b+6*c+21*d ≤ 2142) (old : a+b+c+d ≤ 335) :
    a+b+c+d+e+f ≤ 402 := by
  omega

theorem eighteen (edges : Nat) (deletionBound : 15*edges ≤ 9*404+8*402+405) : edges ≤ 483 := by
  omega

end FleetHelpers.MarkedNine

#print axioms FleetHelpers.MarkedNine.seventeen
#print axioms FleetHelpers.MarkedNine.eighteen
