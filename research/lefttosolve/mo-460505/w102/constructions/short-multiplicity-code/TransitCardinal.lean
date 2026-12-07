import Init.Omega

namespace TransitCardinal

theorem short_host_capacity (r : Nat) (partners : 3*r ≤ 111) : r ≤ 37 := by omega

theorem fixed_short_conflict (r : Nat) (rPositive : 0 < r) (partners : 3*r ≤ 111)
    (invariant : r=0 ∨ r=109) : False := by omega

theorem fixed_short_exists_by_orbits (fixed moving : Nat)
    (orbits : fixed + 109*moving = 112) : fixed > 0 := by omega

theorem support_intersects (weight atPivot : Nat) (degree_count : 436 ≤ 364+3*weight)
    (pivot_weight : atPivot ≤ 12) : atPivot < weight := by omega

theorem support_spans (count : Nat) (all_hosts : 9*72 ≤ count) (size_bound : count ≤ 364) :
    False := by omega

theorem fixed_hyperplane_exists_by_orbits (fixed paired : Nat)
    (orbits : fixed + 2*paired = 1093) : fixed > 0 := by omega

end TransitCardinal
