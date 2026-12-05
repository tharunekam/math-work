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

/-- Count the members of U lying on a triangle, weighting each vertex by its
number of incident triangles in the specified family. -/
theorem selected_triangle_incidences {V : Type*} {G : SimpleGraph V}
    (nodes : Finset (TriangleNode G)) (U : Finset V) [DecidableEq V] :
    (∑ t ∈ nodes, (t.val ∩ U).card) = ∑ v ∈ U, (trianglesAt nodes v).card := by
  classical
  calc
    _ = ∑ t ∈ nodes, ∑ v ∈ U, if v ∈ t.val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [and_comm]
    _ = ∑ v ∈ U, ∑ t ∈ nodes, if v ∈ t.val then 1 else 0 := Finset.sum_comm
    _ = _ := by
      simp only [trianglesAt, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro t _
      by_cases member : v ∈ t.val <;> simp [member]

/-- The sum of intersection degrees plus the global count of private vertices is
three times the number of triangles. Together with the vertex incidence count
and the handshaking lemma this gives E+s=n for the intersection graph. -/
theorem sum_triangle_degrees_add_private {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (noFour : ¬ cycleGraph 4 ⊑ G) (four : ∀ v, G.degree v = 4)
    (nodes : Finset (TriangleNode G)) (vertices : Finset V) (inside : ∀ t ∈ nodes, t.val ⊆ vertices) :
    (∑ t ∈ nodes, (meetingTriangles nodes t).card) +
      (vertices.filter (fun v => (trianglesAt nodes v).card = 1)).card = 3 * nodes.card := by
  classical
  let priv := vertices.filter (fun v => (trianglesAt nodes v).card = 1)
  have private_count : (∑ t ∈ nodes, (t.val ∩ priv).card) = priv.card := by
    rw [selected_triangle_incidences]
    calc
      _ = ∑ _v ∈ priv, 1 := Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
      _ = _ := by simp
  change _ + priv.card = _
  rw [← private_count, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _t ∈ nodes, 3 := by
      apply Finset.sum_congr rfl
      intro t ht
      have local_eq : t.val ∩ priv = t.val.filter (fun v => (trianglesAt nodes v).card = 1) := by
        ext v
        simp only [priv, Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inside t ht h.1, h.2⟩⟩
      rw [local_eq]
      exact triangle_degree_add_private G noFour four nodes ht
    _ = _ := by simp [Nat.mul_comm]

end Erdos64C8
