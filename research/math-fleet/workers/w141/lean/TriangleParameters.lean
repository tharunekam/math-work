import TriangleDegrees
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Erdos64C8

open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype (TriangleNode G)]

/-- Number of original vertices belonging to exactly one triangle. -/
noncomputable def privateVertexCount : ℕ :=
  (univ.filter (fun v : V => (trianglesAt (univ : Finset (TriangleNode G)) v).card = 1)).card

/-- A private vertex contributes once when private incidences are counted by triangle. -/
private theorem count_private_by_triangle :
    (∑ t : TriangleNode G, (t.val.filter (fun v =>
      (trianglesAt (univ : Finset (TriangleNode G)) v).card = 1)).card) = privateVertexCount G := by
  classical
  let nodes : Finset (TriangleNode G) := univ
  let privateVertices := univ.filter (fun v : V => (trianglesAt nodes v).card = 1)
  calc
    _ = ∑ t ∈ nodes, ∑ v ∈ privateVertices, if v ∈ t.val then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [privateVertices, nodes, and_comm]
    _ = ∑ v ∈ privateVertices, ∑ t ∈ nodes, if v ∈ t.val then 1 else 0 := Finset.sum_comm
    _ = ∑ _v ∈ privateVertices, 1 := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.card_filter]
      exact (Finset.mem_filter.mp hv).2
    _ = privateVertexCount G := by simp [privateVertexCount, privateVertices, nodes]

variable [DecidableRel G.Adj] [DecidableRel (triangleIntersectionGraph G).Adj]

/-- Global parameters of the intersection graph of the triangles of a covered
square-free quartic graph. Here E counts intersecting pairs, s private vertices,
n original vertices, and T triangles. The identities are E+s=n and n+E=3T. -/
theorem triangle_graph_counts (noFour : ¬ cycleGraph 4 ⊑ G)
    (four : ∀ v, G.degree v = 4) (covered : ∀ v, ∃ t : TriangleNode G, v ∈ t.val) :
    (triangleIntersectionGraph G).edgeFinset.card + privateVertexCount G = Fintype.card V ∧
    Fintype.card V + (triangleIntersectionGraph G).edgeFinset.card = 3 * Fintype.card (TriangleNode G) := by
  classical
  let nodes : Finset (TriangleNode G) := univ
  let K := triangleIntersectionGraph G
  have byVertex := private_triangle_count G nodes univ (by simp) (by
    intro v _
    obtain ⟨t, ht⟩ := covered v
    exact Finset.card_pos.mpr ⟨t, mem_trianglesAt.mpr ⟨Finset.mem_univ t, ht⟩⟩)
    (fun v _ => four v) noFour
  have incidence : 3 * Fintype.card (TriangleNode G) + privateVertexCount G = 2 * Fintype.card V := by
    simpa [privateVertexCount, nodes] using byVertex
  have meeting (t : TriangleNode G) : meetingTriangles nodes t = K.neighborFinset t := by
    ext s
    simp [meetingTriangles, nodes, K, mem_neighborFinset]
  have degree_count (t : TriangleNode G) :
      K.degree t + (t.val.filter (fun v => (trianglesAt nodes v).card = 1)).card = 3 := by
    have h := triangle_degree_add_private G noFour four nodes (s := t) (Finset.mem_univ t)
    rwa [meeting t, card_neighborFinset_eq_degree] at h
  have handshake : 2 * K.edgeFinset.card + privateVertexCount G = 3 * Fintype.card (TriangleNode G) := by
    rw [← K.sum_degrees_eq_twice_card_edges, ← count_private_by_triangle G, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _t : TriangleNode G, 3 := Finset.sum_congr rfl (fun t _ => degree_count t)
      _ = _ := by simp [Nat.mul_comm]
  change K.edgeFinset.card + privateVertexCount G = Fintype.card V ∧
    Fintype.card V + K.edgeFinset.card = 3 * Fintype.card (TriangleNode G)
  omega

end Erdos64C8
