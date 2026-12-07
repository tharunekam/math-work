prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.MarkedNinetyFour

theorem linkIdentity (s forced h first remaining link : Int)
    (rowSum : s = first + remaining)
    (ordinaryLink : link = 9 - forced - h)
    (markedLink : link = 6 + 2*h - remaining) :
    first = s + 3 - forced - 3*h := by omega

theorem unmarkedForkDegree (s forced first : Int)
    (binary : first = 0 ∨ first = 1)
    (identity : first = s + 3 - forced) :
    forced = s+2 ∨ forced = s+3 := by omega

theorem markedForkDegree (s forced first : Int)
    (binary : first = 0 ∨ first = 1)
    (identity : first = s + 3 - forced - 3) :
    forced = s-1 ∨ forced = s := by omega

theorem disjointDegreeRanges (s forced : Int)
    (marked : forced = s-1 ∨ forced = s)
    (unmarked : forced = s+2 ∨ forced = s+3) : False := by omega

theorem uniqueMarkedBit (s forced h k a b : Int)
    (_bitH : h = 0 ∨ h = 1) (_bitK : k = 0 ∨ k = 1)
    (bitA : a = 0 ∨ a = 1) (bitB : b = 0 ∨ b = 1)
    (first : a = s + 3 - forced - 3*h)
    (second : b = s + 3 - forced - 3*k) : h = k ∧ a = b := by omega

theorem rootOfSixtyFour (d : Int) (lower : 18 ≤ d)
    (degreeAverage : 10*d ≤ 3*64) :
    64-d = 45 ∨ 64-d = 46 := by omega

theorem rootOfSixtyFive (d : Int) (lower : 18 ≤ d)
    (degreeAverage : 10*d ≤ 3*65) :
    65-d = 46 ∨ 65-d = 47 := by omega

theorem ninePointRoot (e m : Int)
    (edgeSize : e = 45 ∨ e = 46 ∨ e = 47)
    (deletionAverage : 6*e ≤ 9*m) :
    30 ≤ m ∧ (e = 46 → 31 ≤ m) ∧ (e = 47 → 32 ≤ m) := by omega

theorem newForks (z ordinary newOrdinary newHoles newForks : Int)
    (oldSize : ordinary = 65-z) (newSize : newOrdinary = 94-ordinary)
    (holeCount : newHoles = 2)
    (pairPartition : newOrdinary + newHoles + newForks = 45) :
    newForks = 14-z := by omega

end FleetHelpers.MarkedNinetyFour
