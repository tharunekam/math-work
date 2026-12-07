import Init

namespace Erdos712.E270Pair

/-- Two vertices whose fourteen-point deletions both have (E,A,H)=(217,67,16).
The parameters are the pair's ordinary and hole codegrees, its 0/1 arc indicator,
and the counts on the thirteen-point complement. -/
theorem signed_codegree_at_most_seven
    (c h a E H A : Int)
    (hh : 0 ≤ h ∧ h ≤ 3) (ha : a = 0 ∨ a = 1)
    (hE : E = 164 + c) (hH : H = 13 + h) (hA : A = 56 + a)
    (fork : c + h + 3 * a ≤ 13)
    (cap : E - H ≤ 159)
    (atTop : E - H = 159 → E = 169 ∨ E = 171)
    (at172 : E = 172 → 15 ≤ H)
    (at173 : E = 173 → H ≤ 17 → 48 ≤ A → A = 57)
    (at174 : E = 174 → 18 ≤ H) :
    c - h ≤ 7 ∧ (c - h = 7 → h = 0) := by
  constructor
  · by_contra bad
    have top : E - H = 159 := by omega
    rcases atTop top with h169 | h171 <;> omega
  · intro seven
    by_cases one : h = 1
    · have e : E = 172 := by omega
      have := at172 e
      omega
    by_cases two : h = 2
    · have e : E = 173 := by omega
      have holes : H ≤ 17 := by omega
      have arcs : 48 ≤ A := by omega
      have := at173 e holes arcs
      omega
    by_cases three : h = 3
    · have e : E = 174 := by omega
      have := at174 e
      omega
    omega

/-- Two tight five-row outneighbors both deleting to (216,68,15) share a hole. -/
theorem common_hole_of_two_five_row_targets
    (c h : Int) (nonnegative : 0 ≤ h) (pairPartition : c + h = 8)
    (atTop : (162 + c) - (11 + h) = 159 →
      162 + c = 169 ∨ 162 + c = 171) : 1 ≤ h := by
  by_contra bad
  have z : h = 0 := by omega
  have top : (162 + c) - (11 + h) = 159 := by omega
  rcases atTop top with h169 | h171 <;> omega

end Erdos712.E270Pair
