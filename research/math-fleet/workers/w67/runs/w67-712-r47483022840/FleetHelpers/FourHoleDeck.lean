prelude
import Init.Omega

namespace FleetHelpers.FourHoleDeck

theorem uncoveredDeletion (ordinary degree child : Int)
    (edges : ordinary = 128) (atUncovered : degree = 30)
    (deletion : child = ordinary - degree) : child = 98 := by omega

theorem equalityForcesTilt (own others : Int)
    (sum : own + others = 12 * 90) (oneBound : own ≤ 90)
    (otherBound : others ≤ 11 * 90) : own = 90 := by omega

theorem improvedTwelve (f h : Int) (cap : f ≤ 124) (tilt : f - h ≤ 120)
    (fourHoles : h = 4 → f + h ≤ 127) : 2 * f - h ≤ 243 := by omega

theorem equalityTwelve (f h : Int) (cap : f ≤ 124) (tilt : f - h ≤ 120)
    (tight : 2 * f - h = 243) :
    (f = 123 ∧ h = 3) ∨ (f = 124 ∧ h = 5) := by omega

theorem improvedThirteen (f h deck : Int) (cap : f ≤ 161)
    (identity : deck = 10 * (2 * f - h)) (deletions : deck ≤ 13 * 243) :
    2 * f - h ≤ 315 ∧ 3 * f - h ≤ 476 := by omega

theorem equalityThirteen (f h : Int) (cap : f ≤ 161)
    (pairCap : 2 * f - h ≤ 315) (tight : 3 * f - h = 476) :
    f = 161 ∧ h = 7 := by omega

theorem sevenHoleImprovement (f h : Int) (cap : f ≤ 161)
    (pairCap : 2 * f - h ≤ 315) (sevenHoles : h = 7 → f ≤ 160) :
    3 * f - h ≤ 475 := by omega

theorem regularForkDegree (h p forks : Int) (regular : p - h = 31)
    (partition : p + h + forks = 55) : forks = 24 - 2 * h := by omega

theorem regularPairDeficit (p h forks deficit : Int)
    (partition : p + h + forks = 10) (definition : deficit = 6 - (p - h)) :
    deficit = forks - 4 + 2 * h := by omega

theorem deficitBudget (degree holes signedDegreeSum deficitSum : Int)
    (regular : degree - holes = 31) (handshake : signedDegreeSum = 2 * (degree - holes))
    (deficits : deficitSum = 11 * 6 - signedDegreeSum) : deficitSum = 4 := by omega

#print axioms uncoveredDeletion
#print axioms equalityForcesTilt
#print axioms improvedTwelve
#print axioms equalityTwelve
#print axioms improvedThirteen
#print axioms equalityThirteen
#print axioms sevenHoleImprovement
#print axioms regularForkDegree
#print axioms regularPairDeficit
#print axioms deficitBudget

end FleetHelpers.FourHoleDeck
