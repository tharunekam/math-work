prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.SignedTenSixtySix

theorem tenPointScore (ordinary holes : Int) (nonnegative : 0 ≤ holes)
    (absoluteCap : ordinary ≤ 75)
    (atZero : holes = 0 → ordinary ≤ 66)
    (atOne : holes = 1 → ordinary ≤ 68)
    (atTwo : holes = 2 → ordinary ≤ 70)
    (atThree : holes = 3 → ordinary ≤ 72)
    (atFour : holes = 4 → ordinary ≤ 74) :
    ordinary - 2 * holes ≤ 66 := by
  omega

theorem ninePointRootOfFortySeven (ordinary maximumDeletion : Int)
    (size : ordinary = 47) (deletionAverage : 6 * ordinary ≤ 9 * maximumDeletion) :
    32 ≤ maximumDeletion := by
  omega

theorem oneHoleRootAlternative (deletionSum holeSum otherSum : Int)
    (deletionIdentity : deletionSum = 7 * 69)
    (partition : deletionSum = holeSum + otherSum)
    (threeHoleRoots : holeSum ≤ 3 * 46)
    (sevenOtherRoots : otherSum ≤ 7 * 49) : False := by
  omega

theorem oneHoleTwoLargeRoots (deletionSum holeSum otherSum : Int)
    (deletionIdentity : deletionSum = 7 * 69)
    (partition : deletionSum = holeSum + otherSum)
    (atMostOneAtFortySeven : holeSum ≤ 47 + 2 * 46)
    (sevenOtherRoots : otherSum ≤ 7 * 49) : False := by
  omega

theorem elevenPointScore (score : Int) (deletionCap : 8 * score ≤ 11 * 66) :
    score ≤ 90 := by omega

theorem twelvePointScore (score : Int) (deletionCap : 9 * score ≤ 12 * 90) :
    score ≤ 120 := by omega

theorem thirteenPointScore (score : Int) (deletionCap : 10 * score ≤ 13 * 120) :
    score ≤ 156 := by omega

theorem fourteenPointScore (score : Int) (deletionCap : 11 * score ≤ 14 * 156) :
    score ≤ 198 := by omega

theorem fifteenPointScore (score : Int) (deletionCap : 12 * score ≤ 15 * 198) :
    score ≤ 247 := by omega

theorem sixteenPointScore (score : Int) (deletionCap : 13 * score ≤ 16 * 247) :
    score ≤ 304 := by omega

theorem seventeenPointScore (score : Int) (deletionCap : 14 * score ≤ 17 * 304) :
    score ≤ 369 := by omega

theorem eighteenPointScore (score : Int) (deletionCap : 15 * score ≤ 18 * 369) :
    score ≤ 442 := by omega

theorem lowHoleEleven (ordinary holes : Int) (score : ordinary - 2 * holes ≤ 90)
    (holeCap : holes ≤ 2) : ordinary ≤ 94 := by omega

theorem lowHoleTwelve (ordinary holes : Int) (score : ordinary - 2 * holes ≤ 120)
    (holeCap : holes ≤ 2) : ordinary ≤ 124 := by omega

end FleetHelpers.SignedTenSixtySix
