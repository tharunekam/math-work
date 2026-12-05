import RankOneInner

namespace Erdos132.RankOneMiddle
open Erdos132.RankOneInner
open scoped Classical

def det (u v w : Plane) : ℝ :=
  (v.ofLp 0 - u.ofLp 0) * (w.ofLp 1 - u.ofLp 1) -
  (v.ofLp 1 - u.ofLp 1) * (w.ofLp 0 - u.ofLp 0)

/-- The two other outer neighbors lie on opposite sides of the ray from u to v. -/
def Middle (O : Finset Plane) (d : ℝ) (u v : Plane) : Prop :=
  dist v u = d ∧ ∃ a ∈ O, ∃ c ∈ O, dist a u = d ∧ dist c u = d ∧
    det u v a < 0 ∧ 0 < det u v c

/-- Vesztergombi's middle-neighbor restriction. It applies before deletion as long
as the defining vertex is outer. -/
theorem target_has_no_inner {S O : Finset Plane} {d : ℝ} (hd : 0 < d)
    (hrank : (upper S d).card ≤ 1) (hOS : O ⊆ S)
    {u v : Plane} (hu : ¬ Inner S u) (h : Middle O d u v) :
    innerNeighbors S d v = ∅ := by
  classical
  obtain ⟨hv, a, ha, c, hc, had, hcd, left, right⟩ := h
  apply Finset.filter_eq_empty_iff.mpr
  intro w hw hwi
  obtain ⟨hwv, hi⟩ := hwi
  have eqn : w = u := middle_no_other_inner hd hrank (hOS ha) (hOS hc) hw hi
    had hv hcd hwv left right
  exact hu (eqn ▸ hi)

/-- The receiving term in the charge is supported on outer sites of inner degree zero. -/
theorem receiving_inner_degree {S O : Finset Plane} {d : ℝ} (hd : 0 < d)
    (hrank : (upper S d).card ≤ 1) (hOS : O ⊆ S)
    (outer : ∀ u ∈ O, ¬ Inner S u) (v : Plane)
    (received : 0 < (O.filter (fun u => Middle O d u v)).card) :
    (innerNeighbors S d v).card = 0 := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_pos.mp received
  obtain ⟨hO, middle⟩ := Finset.mem_filter.mp hu
  rw [target_has_no_inner hd hrank hOS (outer u hO) middle, Finset.card_empty]

#print axioms Erdos132.RankOneMiddle.receiving_inner_degree
end Erdos132.RankOneMiddle
