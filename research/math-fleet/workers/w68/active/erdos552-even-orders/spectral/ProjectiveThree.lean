import Mathlib

namespace W68Erdos552.Spectral.ProjectiveThree

/-- The normalized projective coordinates (1,y,z), (0,1,z), and (0,0,1)
over the field with three elements, using indices 0 through 12. -/
def coordinates (i : Fin 13) : ℕ × ℕ × ℕ :=
  if i.val < 9 then (1, i.val / 3, i.val % 3)
  else if i.val < 12 then (0, 1, i.val - 9) else (0, 0, 1)

/-- Incidence of a projective point and a projective line is orthogonality. -/
def incident (p l : Fin 13) : Bool :=
  let x := coordinates p
  let y := coordinates l
  (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2) % 3 == 0

abbrev Vertex := Bool × Fin 13

/-- The Boolean coordinate distinguishes projective points from projective lines. -/
def adjacent (u v : Vertex) : Bool := (u.1 != v.1) && incident u.2 v.2

def neighbors (v : Vertex) : Finset Vertex :=
  Finset.univ.filter fun w => adjacent v w = true

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- All 26 vertices have four distinct neighbors. -/
theorem degree_four : ∀ v : Vertex, (neighbors v).card = 4 := by decide

/-- Each pair of equal-type distinct vertices has precisely one common neighbor;
a mixed-type pair has none. This certifies the complete bipartite leave. -/
theorem common_neighbors : ∀ u v : Vertex, u ≠ v →
    ((neighbors u) ∩ (neighbors v)).card = (if u.1 = v.1 then 1 else 0) := by decide

theorem incidence_symmetric : ∀ u v : Vertex, adjacent u v = adjacent v u := by decide

theorem incidence_loopless : ∀ v : Vertex, adjacent v v = false := by decide

/-- Its order satisfies the degree-four band at c = 0 and the square condition with θ=-4. -/
theorem sharp_order : Fintype.card Vertex = 26 ∧ (4+1)^2 ≤ 26 ∧ 26 < (4+3)^2 ∧
    (26 : ℤ) = (4-1)^2 + 1 + (-4)^2 := by decide

end W68Erdos552.Spectral.ProjectiveThree
