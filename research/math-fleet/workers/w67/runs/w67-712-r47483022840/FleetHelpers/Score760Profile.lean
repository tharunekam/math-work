import Mathlib.Tactic

namespace FleetHelpers.Score760Profile

/-- Every integer outdegree has twice its fork count at least ten times its
outdegree minus thirty. The only roots of the difference are five and six. -/
theorem fork_tangent (d : ℤ) : 10 * d - 30 ≤ d * (d - 1) := by
  by_cases hd : d ≤ 5
  · have h := mul_nonneg (show 0 ≤ 5 - d by omega) (show 0 ≤ 6 - d by omega)
    nlinarith only [h]
  · have h := mul_nonneg (show 0 ≤ d - 5 by omega) (show 0 ≤ d - 6 by omega)
    nlinarith only [h]

/-- Summing the tangent inequality over fourteen rows gives e+5a ≤574. -/
theorem fourteen_budget (e a : ℕ) (tangent : e + 5 * a ≤ 574)
    (low : e = 217 → a ≤ 70) (upper : 218 ≤ e → 2 * e + a ≤ 505) :
    e + a ≤ 287 := by
  by_cases h : e ≤ 216
  · omega
  by_cases h' : e = 217
  · have := low h'
    omega
  · have := upper (by omega)
    omega

/-- The sixteen by fifteen matrix of pair-deletion deficits has sixteen units in total. -/
theorem vertex_type (b s T : ℤ) (hb : 0 ≤ b) (hs : 0 ≤ s) (hs' : s ≤ 10)
    (hT : 0 ≤ T) (hT' : T ≤ 16) (row : T = 40 + 12 * s - 13 * b) :
    3 + s - b = 0 ∨ 3 + s - b = 1 := by omega

theorem blank_or_cover (b q h hi : ℤ) (hq : q ≤ 1) (hi' : hi ≤ h)
    (degree : 4 * b ≤ 20 + q - (h - hi)) :
    b ≤ 5 ∧ (b = 5 → h ≤ hi + 1) := by omega

/-- A cover of four vertices requires all four blank degrees to equal four. -/
theorem four_cover (a b c d : ℕ) (ha : a ≤ 4) (hb : b ≤ 4)
    (hc : c ≤ 4) (hd : d ≤ 4) (cover : 16 ≤ a + b + c + d) :
    a = 4 ∧ b = 4 ∧ c = 4 ∧ d = 4 := by omega

theorem six_required_high_incidences (n q : ℕ) (hq : q ≤ 2) (rows : 16 ≤ n + q) :
    14 ≤ n := by omega

/-- If a vertex covers all but one exceptional triple in the 91-arc case,
each of the three remaining points must individually complete a two-point cover. -/
theorem missing_one (b x y z q r s t : ℤ)
    (bounds : 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t)
    (total : q + r + s + t ≤ 16)
    (dq : 4 * b ≤ 23 + q) (dr : 4 * x ≤ 23 + r)
    (ds : 4 * y ≤ 23 + s) (dt : 4 * z ≤ 23 + t)
    (cx : 15 ≤ b + x) (cy : 15 ≤ b + y) (cz : 15 ≤ b + z) :
    b = 9 ∧ x = 6 ∧ y = 6 ∧ z = 6 ∧ q = 13 ∧ r = 1 ∧ s = 1 ∧ t = 1 := by
  obtain ⟨hq, hr, hs, ht⟩ := bounds
  omega

/-- With two missed exceptions at every vertex, a two-point cover consumes
the complete deficit budget on its endpoints. -/
theorem tight_pair (b c q r missedB missedC : ℤ)
    (db : 4 * b ≤ 24 + q - missedB) (dc : 4 * c ≤ 24 + r - missedC)
    (hb : 2 ≤ missedB) (hc : 2 ≤ missedC) (cap : q + r ≤ 16)
    (cover : 15 ≤ b + c) :
    b + c = 15 ∧ q + r = 16 ∧ missedB = 2 ∧ missedC = 2 := by omega

end FleetHelpers.Score760Profile
#print axioms FleetHelpers.Score760Profile.fork_tangent
#print axioms FleetHelpers.Score760Profile.fourteen_budget
#print axioms FleetHelpers.Score760Profile.vertex_type
#print axioms FleetHelpers.Score760Profile.blank_or_cover
#print axioms FleetHelpers.Score760Profile.four_cover
#print axioms FleetHelpers.Score760Profile.six_required_high_incidences
#print axioms FleetHelpers.Score760Profile.missing_one
#print axioms FleetHelpers.Score760Profile.tight_pair
