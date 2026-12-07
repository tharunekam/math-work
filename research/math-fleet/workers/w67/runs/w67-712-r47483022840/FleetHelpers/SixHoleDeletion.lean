prelude
import Init.Omega

namespace FleetHelpers.SixHoleDeletion

theorem orderElevenTilt (score deletionSum : Int)
    (deck : deletionSum = 8 * score) (upper : deletionSum ≤ 11 * 66) :
    score ≤ 90 := by omega

theorem orderTwelveTilt (score deletionSum : Int)
    (deck : deletionSum = 9 * score) (upper : deletionSum ≤ 12 * 90) :
    score ≤ 120 := by omega

theorem tightPair (sigma pairWeight : Int)
    (doubleDeletion : 155 - 35 - (35 + sigma) + pairWeight = 90) :
    pairWeight = 5 + sigma := by omega

theorem tightTriple (sigma weight : Int) (sigmaNonneg : 0 ≤ sigma)
    (tripleUpper : 155 - 35 - 35 - (35 + sigma) + 5 +
        (5 + sigma) + (5 + sigma) - weight ≤ 66) (weightUpper : weight ≤ 1) :
    sigma ≤ 2 ∧ sigma - 1 ≤ weight ∧ weight ≠ -2 := by omega

theorem tightCounts (n0 n1 n2 onTightExtra : Nat)
    (vertices : n0 + n1 + n2 = 13) (excess : n1 + 2 * n2 = 10)
    (holeIncidences : 2 * n0 + onTightExtra ≤ 6) :
    n0 = 3 ∧ n1 = 10 ∧ n2 = 0 ∧ onTightExtra = 0 := by omega

theorem atMostOneShared (h forks : Nat) (pairBudget : forks + 3 * h = 5) :
    h ≤ 1 := by omega

theorem projectedDegrees (ordinary holeDegree tilted forks : Int)
    (degreeSplit : tilted = ordinary - 2 * holeDegree) (equality : tilted = 30)
    (partition : ordinary + holeDegree + forks = 55) :
    ordinary = 30 + 2 * holeDegree ∧ forks = 25 - 3 * holeDegree := by omega

theorem projectedPair (ordinary holes deficit forks : Int)
    (deficitDef : deficit = 6 - (ordinary - 2 * holes))
    (partition : ordinary + holes + forks = 10) :
    forks = 4 - 3 * holes + deficit := by omega

theorem outsiderTen (z ordinary : Int)
    (deleteThree : ordinary = 155 - 3 * 35 + 3 * 5 - z) :
    ordinary = 65 - z := by omega

theorem outsiderDegree (u v w d : Int)
    (inclusionExclusion : d = 36 - 3 * 6 + u + v + w)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) :
    d = 18 + u + v + w ∧ 18 ≤ d ∧ d ≤ 21 := by omega

#print axioms orderElevenTilt
#print axioms orderTwelveTilt
#print axioms tightPair
#print axioms tightTriple
#print axioms tightCounts
#print axioms atMostOneShared
#print axioms projectedDegrees
#print axioms projectedPair
#print axioms outsiderTen
#print axioms outsiderDegree

end FleetHelpers.SixHoleDeletion
