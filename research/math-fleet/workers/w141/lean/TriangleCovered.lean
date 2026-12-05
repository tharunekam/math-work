import TriangleFreeCase
import TriangleParameters

namespace Erdos64C8

open SimpleGraph

/-- Three pairwise adjacent vertices give an actual triangle node containing v. -/
theorem triangle_through_of_witness {V : Type*} {G : SimpleGraph V} {v p x : V}
    (vp : G.Adj v p) (px : G.Adj p x) (vx : G.Adj v x) :
    ∃ t : TriangleNode G, v ∈ t.val := by
  classical
  exact ⟨⟨{v, p, x}, is3Clique_triple_iff.mpr ⟨vp, vx, px⟩⟩, by simp⟩

/-- In the bounded quartic case any vertex that misses all triangles already
yields the required eight-cycle. Thus a counterexample has triangle coverage. -/
theorem bounded_quartic_triangle_cover {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 4)
    (noFour : ¬ cycleGraph 4 ⊑ G) (noEight : ¬ cycleGraph 8 ⊑ G)
    (order : Fintype.card V ≤ 20) (v : V) : ∃ t : TriangleNode G, v ∈ t.val := by
  by_contra missing
  apply noEight
  refine W141.LeafPaths.triangle_free_vertex_forces_eight G v regular noFour ?_ order
  intro p x vp px vx
  exact missing (triangle_through_of_witness vp px vx)

/-- The actual intersection graph of a bounded counterexample satisfies both
parameter identities, with no triangle-coverage hypothesis left to discharge. -/
theorem bounded_quartic_triangle_counts {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype (TriangleNode G)] [DecidableRel (triangleIntersectionGraph G).Adj]
    (regular : ∀ v, G.degree v = 4) (noFour : ¬ cycleGraph 4 ⊑ G)
    (noEight : ¬ cycleGraph 8 ⊑ G) (order : Fintype.card V ≤ 20) :
    (triangleIntersectionGraph G).edgeFinset.card + privateVertexCount G = Fintype.card V ∧
    Fintype.card V + (triangleIntersectionGraph G).edgeFinset.card = 3 * Fintype.card (TriangleNode G) :=
  triangle_graph_counts G noFour regular
    (bounded_quartic_triangle_cover G regular noFour noEight order)

end Erdos64C8
