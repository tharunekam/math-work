import W868Draft.FiveWordCayleyGraph
import W868Draft.FiveWordCoordinateBridge
import W868Draft.FiveWordCertificate

/-!
# FiveWordSharpGap

The five-word graph is four-clique-free and exhibits the sharp gap between finite edge palettes and countable triangle-free covers.
-/

namespace W868.FiveWordRamsey

theorem graph_cliqueFree : graph.CliqueFree 4 := by
  by_contra bad
  obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp bad
  have edge (i j : Fin 4) (h : i ≠ j) : graph.Adj (f i) (f j) := f.toHom.map_adj h
  exact no_four_positiveVectors W868.FiveWord.no_tetrahedron
    (edge 0 1 (by decide)) (edge 0 2 (by decide)) (edge 0 3 (by decide))
    (edge 1 2 (by decide)) (edge 1 3 (by decide)) (edge 2 3 (by decide))

/-- A single K₄-free Cayley graph has a countable triangle-free cover,
but every finite edge colouring contains a monochromatic triangle. -/
theorem sharp_palette_gap :
    graph.CliqueFree 4 ∧ Erdos595.IsCountableUnionOfTriangleFree graph ∧
    ∀ (K : Type) [Finite K] (paint : Sym2 Vertex → K),
      ∃ x y z, graph.Adj x y ∧ graph.Adj y z ∧ graph.Adj x z ∧
        paint s(x,y) = paint s(y,z) ∧ paint s(y,z) = paint s(x,z) :=
  ⟨graph_cliqueFree,graph_countably_coverable,fun _ _ => graph_finite_ramsey⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.sharp_palette_gap
