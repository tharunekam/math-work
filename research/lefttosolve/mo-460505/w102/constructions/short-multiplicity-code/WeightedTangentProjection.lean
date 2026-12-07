prelude
import Init.Omega

namespace WeightedTangentProjection

/-- A pair of projected planes sharing a tangent forces at least thirty
point-only planes in its span solid. Every incident projected plane accounts
for 13, 4 or 1 points of the solid according to its section. -/
theorem point_only_lower (p line point inc : Int)
    (hp : 2 ≤ p) (total : p + line + point = 72)
    (capacity : 13*p + 4*line + point ≤ inc) (bound : inc ≤ 216) :
    30 ≤ point := by omega

/-- Rounding the ordinary pair estimate becomes exact because the two
disjoint incidence counts are each multiples of three. -/
theorem single_tangent (jP jQ point w : Int)
    (at_least : 30 ≤ point) (covered : point ≤ 3*jP + 3*jQ + 3*w + 1) :
    30 ≤ 3*jP + 3*jQ + 3*w := by omega

/-- A third plane on the tangent occupies all three ordinary incidence slots
and also occupies an incidence at its marked point. -/
theorem triple_tangent (jP jQ point w : Int)
    (at_least : 30 ≤ point) (covered : point ≤ 3*jP + 3*jQ + 3*w - 3) :
    33 ≤ 3*jP + 3*jQ + 3*w := by omega

/-- A plane on a triply shared tangent has just one shared mark.
All its other marked weight is private. -/
theorem triple_private (j W w H : Int) (local_degree : W+j=21)
    (private_weight : H+w=W) (pair_bound : w≤9) : 12≤H+j := by omega

/-- Interpolate at the adjacent integer degrees two and three. -/
theorem private_interpolation (k j H W shared : Int)
    (local_degree : W+j=19+k) (private_weight : H+shared=W)
    (shared_upper : shared≤9*k) (private_lower : 4-k≤H)
    (nonnegative : 0≤j) : 7≤H+2*k+j := by
  by_cases hk : k≤2
  · omega
  · omega

/-- Aggregate the weighted tangent-edge inequality. A and B are twice the
weighted sums of edge endpoint disjoint counts and shared mark weights. -/
theorem edge_aggregate (D L S gap T X E A B privateSimple privateTriple : Int)
    (edge : 60*L-81*T≤A+3*B) (degree_sum : A≤16*D-6*X)
    (all_marks : B+privateSimple+privateTriple=3*S)
    (count_private : privateSimple=gap-6*T+E)
    (triple_private_weight : 108*T≤3*privateTriple+X)
    (line_pairs : 6*L+4104=2*D+9*S) :
    4*D+81*S+5*X+3*gap+9*T+3*E≤41040 := by omega

/-- Deduce the strongest analytic bound from the weighted incidence sum and
the independent lower bound for the surplus on nontriple planes. -/
theorem square_bound (D S half gap T X E : Int)
    (nonnegative : 0 ≤ T ∧ 0 ≤ X ∧ 0 ≤ E)
    (even : S=2*half)
    (identity : 2*D+9*S+3*gap=4968)
    (weighted : 4*D+81*S+5*X+3*gap+9*T+3*E≤41040)
    (interpolation : 3*gap-216-2*D-9*T+X≤3*E) :
    S≤498 := by
  have first : 2*D+72*S≤36072 := by omega
  have second : 63*S-2*D+6*X≤31320 := by omega
  have linear_bound : 135*S≤67392 := by omega
  omega

end WeightedTangentProjection
