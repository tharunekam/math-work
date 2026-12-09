import W868Draft.FiveWordProductCover
import W868Draft.FiveWordSharpGap
import W868Draft.ReducedCliqueFree

/-!
# FiveWordProductGap

Four-clique-freeness and the finite-versus-countable palette gap in reduced products of the five-word boxes.
-/

namespace W868.FiveWordRamsey

open Filter W868.ReducedGraphs

theorem boxGraph_cliqueFree (n : ℕ) : (boxGraph n).CliqueFree 4 := by
  by_contra bad
  obtain ⟨copy⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp bad
  exact no_four_positiveVectors W868.FiveWord.no_tetrahedron
    (copy.toHom.map_adj (show (0 : Fin 4) ≠ 1 by decide))
    (copy.toHom.map_adj (show (0 : Fin 4) ≠ 2 by decide))
    (copy.toHom.map_adj (show (0 : Fin 4) ≠ 3 by decide))
    (copy.toHom.map_adj (show (1 : Fin 4) ≠ 2 by decide))
    (copy.toHom.map_adj (show (1 : Fin 4) ≠ 3 by decide))
    (copy.toHom.map_adj (show (2 : Fin 4) ≠ 3 by decide))

/-- Arbitrarily large reduced products of the finite Ramsey boxes still
have exactly a countable triangle-avoiding palette when their dimensions
escape every fixed value along the proper filter. -/
theorem unbounded_reduced_product_gap {I : Type*} (F : Filter I) [F.NeBot] (dim : I → ℕ)
    (escape : ∀ n, ¬ ∃ᶠ i in F, dim i = n) :
    let R := reduced F (fun i => boxGraph (dim i))
    R.CliqueFree 4 ∧ Erdos595.IsCountableUnionOfTriangleFree R ∧
    ∀ (K : Type) [Finite K] (paint : Sym2 (F.Product (fun i => Box (dim i))) → K),
      ∃ x y z, R.Adj x y ∧ R.Adj y z ∧ R.Adj x z ∧
        paint s(x,y) = paint s(y,z) ∧ paint s(y,z) = paint s(x,z) :=
  ⟨reduced_cliqueFree F _ 4 (fun i => boxGraph_cliqueFree (dim i)),
    product_countably_coverable F dim,fun K _ p => unbounded_product_finite_ramsey F dim escape K p⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.unbounded_reduced_product_gap
