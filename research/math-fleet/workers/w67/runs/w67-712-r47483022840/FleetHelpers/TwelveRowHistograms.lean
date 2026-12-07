prelude
import Init.Omega

namespace FleetHelpers.TwelveRowHistograms

/-- Twelve outgoing rows of size at most five, with ninety forks,
have at least six rows of size five. -/
theorem six_large_rows (n0 n1 n2 n3 n4 n5 : Nat)
    (vertices : n0 + n1 + n2 + n3 + n4 + n5 = 12)
    (forks : n2 + 3 * n3 + 6 * n4 + 10 * n5 = 90) :
    6 ≤ n5 := by
  omega

theorem low_degree_facet (n0 n1 n2 n3 n4 n5 : Nat)
    (vertices : n0 + n1 + n2 + n3 + n4 + n5 = 12)
    (forks : n2 + 3 * n3 + 6 * n4 + 10 * n5 = 90) :
    2 * n3 ≤ n4 + 6 * n2 := by
  omega

theorem total_arc_bounds (n0 n1 n2 n3 n4 n5 : Nat)
    (vertices : n0 + n1 + n2 + n3 + n4 + n5 = 12)
    (forks : n2 + 3 * n3 + 6 * n4 + 10 * n5 = 90) :
    45 ≤ n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 ∧
      n1 + 2 * n2 + 3 * n3 + 4 * n4 + 5 * n5 ≤ 52 := by
  omega

theorem few_low_rows (n0 n1 n2 n3 n4 n5 : Nat)
    (vertices : n0 + n1 + n2 + n3 + n4 + n5 = 12)
    (forks : n2 + 3 * n3 + 6 * n4 + 10 * n5 = 90) :
    n0 + n1 ≤ 3 := by
  omega

theorem low_rows_not_two (n0 n1 n2 n3 n4 n5 : Nat)
    (vertices : n0 + n1 + n2 + n3 + n4 + n5 = 12)
    (forks : n2 + 3 * n3 + 6 * n4 + 10 * n5 = 90) :
    n0 + n1 ≠ 2 := by
  omega

#print axioms six_large_rows
#print axioms low_degree_facet
#print axioms total_arc_bounds
#print axioms few_low_rows
#print axioms low_rows_not_two
end FleetHelpers.TwelveRowHistograms
