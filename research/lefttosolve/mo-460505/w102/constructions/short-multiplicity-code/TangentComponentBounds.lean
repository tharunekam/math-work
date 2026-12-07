prelude
import Init.Omega

namespace TangentComponentBounds

/-- A solid containing a marked triangle or a four-plane clique uses at most
three flags at each ordinary point. Its short weight is at most 51−12. -/
theorem solid_point_only (inside lines points marked weight : Nat)
    (total : inside+lines+points=72) (weight_bound : weight≤39)
    (flags : 13*inside + 4*lines + points + 3*marked ≤ 120 + 3*weight) :
    17 + 3*inside + marked ≤ points := by omega

theorem triangle_disjoint (inside points disjoint : Nat)
    (triangle : 3≤inside) (point_only : 26 + 3*inside ≤ points)
    (miss : points≤disjoint) : 35≤disjoint := by omega

theorem four_clique_disjoint (inside points disjoint : Nat)
    (clique : 4≤inside) (point_only : 27+3*inside≤points)
    (miss : 2*points≤disjoint) : 78≤disjoint := by omega

/-- The 15 singly occupied ordinary points in a complete five-vertex component
have thirty remaining slots; at most fifteen pair-matched secants cover two double marks. -/
theorem five_clique_disjoint (a b p d : Nat) (secants : a≤15)
    (slots : a+3*b≤30) (external : a+b+p=67) (miss : 3*p≤d) : 141≤d := by omega

theorem degree_deficit_with_complete (c delta below n : Nat)
    (vertices : 5*c+n=72) (other_degrees : below≤3*n)
    (degrees : 20*c+below+delta=288) : 72≤delta+5*c := by omega

theorem no_four_graph_deficit (reg high low degree delta : Nat)
    (vertices : 5*reg+high+low=72) (mixed : high≤2*low)
    (degrees : degree≤12*reg+3*high+2*low)
    (deficit : delta+degree=288) : 96≤delta := by omega

theorem no_triangle_graph_deficit (reg high low degree delta : Nat)
    (vertices : 5*reg+high+low=72) (mixed : 3*high≤2*low)
    (degrees : degree≤8*reg+3*high+2*low)
    (deficit : delta+degree=288) : 116≤delta := by omega

/-- The global square bound, split into the geometric branches certified above. -/
theorem square_bound_512 (s half d third gap cliques : Nat)
    (parity : s=2*half) (thirds : d=3*third)
    (incidence : 2*d+9*s+3*gap=4968)
    (pure : 72≤gap+5*cliques)
    (many : 141*cliques≤2*d)
    (one : 0<cliques → 141≤d)
    (none : cliques=0 → (78≤d ∨ (96≤gap ∧ 35≤d) ∨ 116≤gap)) :
    s≤512 := by
  by_cases a : cliques=0
  · obtain h|h|h := none a
    · omega
    · omega
    · omega
  · by_cases b : cliques=1
    · have := one (by omega)
      omega
    · omega

end TangentComponentBounds
