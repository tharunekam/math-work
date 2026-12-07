prelude
import Init.Omega

namespace FleetHelpers.FiniteSignedGap

/-- Clearing denominators in the blowup gives the finite-denominator signed gap. -/
theorem cleared {mass square cube ordinary repeated forks arcPairs signed : Int}
    (hm : 12 ≤ mass)
    (arcs : 2*arcPairs + mass ≤ square)
    (count : 54*signed = 108*ordinary+54*repeated+27*forks-9*cube+
      27*square-81*arcPairs-18*mass)
    (cap : 54*signed ≤ 5*cube-15*square+18*mass+10) :
    3*square + 9*mass - 20 ≤ 2*(14*cube-108*ordinary-54*repeated-27*forks) ∧
    3*square ≤ 2*(14*cube-108*ordinary-54*repeated-27*forks) := by
  omega

#print axioms cleared
end FleetHelpers.FiniteSignedGap
