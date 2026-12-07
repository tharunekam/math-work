prelude
import Init.Omega

namespace ShortPlaneIncidence

/-- Pointwise fibre incidences give the four-to-one short exceptional correction. -/
theorem fibre_capacity (f i s t : Nat)
    (excess : 3 * f ≤ 3 * t + s)
    (ordinary : 3 * t + 9 * f + i ≤ 27 + 3 * f + 3 * s) :
    9 * f + i ≤ 27 + 4 * s := by omega

theorem weight_at_six (f s : Nat) (capacity : 9 * f + 6 ≤ 27 + 4 * s)
    (_no_balanced_triple : f ≠ 3) : 2 * f ≤ 4 + s := by omega

theorem weight_above_six (f i s : Nat) (nine : 9 ≤ i)
    (capacity : 9 * f + i ≤ 27 + 4 * s) : 2 * f ≤ 4 + s := by omega

/-- Congruence and the three available multiplicities force the fibre level counts. -/
theorem six_graph_marginal (a b c A B C : Nat)
    (total : A + B + C = 6)
    (ha : 3*a = A+1) (hb : 3*b = B+1) (hc : 3*c = C+1) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ A = 2 ∧ B = 2 ∧ C = 2 := by omega

theorem three_graph_marginal (a b c A B C : Nat)
    (total : A + B + C = 3)
    (ha : 3*a = A+2) (hb : 3*b = B+2) (hc : 3*c = C+2) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ A = 1 ∧ B = 1 ∧ C = 1 := by omega

/-- Equality in both global budgets is the only possible outcome of mass at least 32. -/
theorem heavy_plane_equality (w d bad large ordinary : Nat)
    (heavy : 32 ≤ w) (deficit : w + d = 36)
    (few : bad ≤ 3*d) (weight_sum : 72 + d ≤ 2*large + 2*bad)
    (lower : 6*large ≤ ordinary) (upper : ordinary ≤ 13*bad) :
    d = 4 ∧ bad = 12 ∧ large = 26 ∧ ordinary = 156 := by omega

/-- The pointed projected-plane count contradicts the all-six equality spectrum. -/
theorem twelve_plane_contradiction (repeated different : Nat)
    (twelve : repeated + different = 12)
    (incidence : 13*repeated + 4*different = 78) : False := by omega

/-- At the rank-five endpoint there is no room for a full host or a nonsecant line. -/
theorem rank_five_endpoint (a b c n t : Nat)
    (hosts : a+b+c = 109)
    (point_incidence : 13*a+4*b+c = 274)
    (short_incidence : n+153 ≤ 4*a+2*b+c)
    (secants : n+153 ≤ 4*a+b+c+t) (available : t ≤ b)
    (at_most_ten : n ≤ 10 → 6*a+t < n+44) :
    n = 11 ∧ a = 0 ∧ b = 55 ∧ c = 54 ∧ t = 55 := by
  have h : 11 ≤ n := by
    by_cases hm : n ≤ 10
    · have hk := at_most_ten hm
      omega
    · omega
  omega

theorem rank_five_positive_support (inside outside heavy : Nat)
    (section_size : inside = 11) (sparseness : heavy ≤ 8)
    (weight : 57 ≤ 2*outside + heavy) : 36 ≤ inside + outside := by omega

end ShortPlaneIncidence

#print axioms ShortPlaneIncidence.fibre_capacity
#print axioms ShortPlaneIncidence.weight_at_six
#print axioms ShortPlaneIncidence.weight_above_six
#print axioms ShortPlaneIncidence.six_graph_marginal
#print axioms ShortPlaneIncidence.three_graph_marginal
#print axioms ShortPlaneIncidence.heavy_plane_equality
#print axioms ShortPlaneIncidence.twelve_plane_contradiction
#print axioms ShortPlaneIncidence.rank_five_endpoint
#print axioms ShortPlaneIncidence.rank_five_positive_support
