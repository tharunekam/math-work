import TriangleIncidences

namespace Erdos64C8

open Finset SimpleGraph

/-- Intersection-graph neighbors of s within an explicit triangle family. -/
noncomputable def meetingTriangles {V : Type*} {G : SimpleGraph V}
    (nodes : Finset (TriangleNode G)) (s : TriangleNode G) : Finset (TriangleNode G) := by
  classical
  exact nodes.filter fun t => (triangleIntersectionGraph G).Adj s t

/-- Partition the neighboring triangles according to their unique vertex on s. -/
theorem meeting_triangles_count {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (noFour : ¬ cycleGraph 4 ⊑ G) (nodes : Finset (TriangleNode G)) (s : TriangleNode G) :
    (meetingTriangles nodes s).card = ∑ v ∈ s.val, ((trianglesAt nodes v).erase s).card := by
  classical
  let fiber (v : V) := (trianglesAt nodes v).erase s
  have apart : ∀ u ∈ s.val, ∀ v ∈ s.val, u ≠ v → Disjoint (fiber u) (fiber v) := by
    intro u us v vs ne
    rw [Finset.disjoint_left]
    intro t htu htv
    obtain ⟨ts, hu⟩ := Finset.mem_erase.mp htu
    have ut := (mem_trianglesAt.mp hu).2
    have vt := (mem_trianglesAt.mp (Finset.mem_erase.mp htv).2).2
    exact ts (triangle_eq_of_shared_pair noFour ut vt us vs ne)
  have same : meetingTriangles nodes s = s.val.biUnion fiber := by
    ext t
    constructor
    · intro ht
      obtain ⟨node, ne, v, vs, vt⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_biUnion.mpr ⟨v, vs, Finset.mem_erase.mpr ⟨ne.symm,
        mem_trianglesAt.mpr ⟨node, vt⟩⟩⟩
    · intro ht
      obtain ⟨v, vs, member⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨ne, incident⟩ := Finset.mem_erase.mp member
      obtain ⟨node, vt⟩ := mem_trianglesAt.mp incident
      exact Finset.mem_filter.mpr ⟨node, ne.symm, v, vs, vt⟩
  rw [same, Finset.card_biUnion apart]

/-- On a triangle the three vertices are partitioned into private vertices and
intersection points, one for each neighboring triangle. -/
theorem triangle_degree_add_private {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (noFour : ¬ cycleGraph 4 ⊑ G) (four : ∀ v, G.degree v = 4)
    (nodes : Finset (TriangleNode G)) {s : TriangleNode G} (hs : s ∈ nodes) :
    (meetingTriangles nodes s).card +
      (s.val.filter (fun v => (trianglesAt nodes v).card = 1)).card = 3 := by
  classical
  rw [meeting_triangles_count noFour, Finset.card_filter, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _v ∈ s.val, 1 := by
      apply Finset.sum_congr rfl
      intro v hv
      have member : s ∈ trianglesAt nodes v := mem_trianglesAt.mpr ⟨hs, hv⟩
      have low := Finset.card_pos.mpr ⟨s, member⟩
      have high := triangle_pair_capacity G noFour nodes v
      rw [four v] at high
      rw [Finset.card_erase_of_mem member]
      split <;> omega
    _ = 3 := by simp [s.property.card_eq]

end Erdos64C8
