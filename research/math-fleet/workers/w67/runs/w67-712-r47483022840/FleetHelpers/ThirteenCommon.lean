import Std.Tactic

namespace FleetHelpers.ThirteenCommon

/-- Edge counts on the old thirteen common and four other low vertices. -/
theorem internal_count (f0 f1 f2 f3 i j k rr ro oo : Nat)
    (edges : f0 + f1 + f2 + f3 = 395) (holes : i + j + k = 28)
    (pair_deficits : rr + ro + oo = 9)
    (common_stars : 2 * rr + ro + 2 + i = k)
    (outsider_pairs : f2 + 3 * f3 + 12 + oo = 60 + k)
    (outsider_degrees : f1 + 2 * f2 + 3 * f3 = 232 + j + 2 * k) :
    f0 + rr + f3 = 172 + k := by omega

/-- The two possible outsider boundaries after the 173/174-edge census. -/
theorem boundary_cases (f0 f3 i k rr : Nat)
    (size : f0 ≤ 172) (tetra : f3 ≤ 3)
    (identity : f0 + rr + f3 = 172 + k)
    (stars : 2 * rr + 2 + i ≤ k)
    (colour : k ≤ 3 → f3 ≤ 2) :
    f0 = 172 ∧ i = 0 ∧ ((k = 2 ∧ rr = 0 ∧ f3 = 2) ∨
      (k = 4 ∧ rr = 1 ∧ f3 = 3)) := by omega

/-- For both boundaries, the number of triples through r and two outside points
is its degree inside the thirteen-point old family minus 37. -/
theorem outsider_pairs_at_vertex (d g t miss deficit : Nat)
    (no_cross_deficits : miss + deficit = 2)
    (common_pair_degrees : 2 * d + g + 12 + deficit = 120)
    (vertex_degree : d + g + t + 21 = 90 + miss) :
    t + 37 = d := by omega

theorem population (n39 n40 n41 : Nat)
    (size : n39 + n40 + n41 = 13)
    (degrees : 39 * n39 + 40 * n40 + 41 * n41 = 516) :
    4 ≤ n39 ∧ 5 ≤ n40 + n41 := by omega

/-- If all thirteen degree-at-least-39 points were mixed in the K=2
boundary, every old pair would have codegree at least seven. -/
theorem impossible_all_mixed (oldCodegreeSum : Nat)
    (count : oldCodegreeSum = 3 * 172)
    (mixed : 78 * 7 ≤ oldCodegreeSum) : False := by omega

end FleetHelpers.ThirteenCommon
#print axioms FleetHelpers.ThirteenCommon.internal_count
#print axioms FleetHelpers.ThirteenCommon.boundary_cases
#print axioms FleetHelpers.ThirteenCommon.outsider_pairs_at_vertex
#print axioms FleetHelpers.ThirteenCommon.population
#print axioms FleetHelpers.ThirteenCommon.impossible_all_mixed
