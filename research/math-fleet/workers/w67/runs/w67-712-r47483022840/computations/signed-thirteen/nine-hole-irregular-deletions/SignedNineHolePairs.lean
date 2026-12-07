import Std

namespace FleetHelpers.SignedNineHolePairs

/-- Coefficient of a triple in the sum of the two parts of a bipartition.
The Boolean flags mark the vertices in the first part. -/
theorem splitCoeff (a b c : Bool) :
    (if a && b && c then (1 : Int) else 0) +
      (if !a && !b && !c then 1 else 0) =
    1 - (if a then 1 else 0) - (if b then 1 else 0) - (if c then 1 else 0) +
      (if a && b then 1 else 0) + (if a && c then 1 else 0) +
      (if b && c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem noSingleSpecial (h : (12 : Int) * (6 + 2) = 2 * (37 + 2)) : False := by
  omega

theorem twoSpecialPair (q : Int) (h : 11 * 7 + q = 2 * (37 + 1)) : q = -1 := by
  omega

/-- The signed complementation equation with k vertices, p vertex pairs,
m specials and e copies of the special pair in the first part. -/
theorem signedSplit (k p m e left right : Int)
    (h : left + right = 161 - (37 * k + m) + (6 * p + (k - 1) * m - 9 * e)) :
    left + right = 161 - 37 * k + 6 * p + (k - 2) * m - 9 * e := by
  rw [Int.sub_mul] at h
  rw [Int.sub_mul]
  omega

/-- The third point of a hole increments the remaining pair's signed codegree. -/
theorem exclusiveSpecialPair (q qAfter : Int) (h : qAfter = q - (-1))
    (cap : qAfter ≤ 6) (ordinaryPair : 6 ≤ q) : False := by
  omega

theorem doubleCount (a b singles doubles : Int) (points : singles + doubles = 11)
    (incidences : a + b + singles + 2 * doubles = 27) :
    doubles = 16 - a - b := by
  omega

end FleetHelpers.SignedNineHolePairs
