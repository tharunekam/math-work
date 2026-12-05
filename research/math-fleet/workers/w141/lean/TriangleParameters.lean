import TriangleDegrees
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Erdos64C8

open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype (TriangleNode G)]

/-- Number of original vertices belonging to exactly one triangle. -/
noncomputable def privateVertexCount : ℕ :=
  (univ.filter (fun v : V => (trianglesAt (univ : Finset (TriangleNode G)) v).card = 1)).card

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
  have degreePrivate := sum_triangle_degrees_add_private G noFour four nodes univ (by simp)
  simp_rw [meeting, card_neighborFinset_eq_degree] at degreePrivate
  have handshake : 2 * K.edgeFinset.card + privateVertexCount G = 3 * Fintype.card (TriangleNode G) := by
    simpa only [nodes, Finset.card_univ, privateVertexCount, K.sum_degrees_eq_twice_card_edges] using degreePrivate
  change K.edgeFinset.card + privateVertexCount G = Fintype.card V ∧
    Fintype.card V + K.edgeFinset.card = 3 * Fintype.card (TriangleNode G)
  omega

end Erdos64C8
