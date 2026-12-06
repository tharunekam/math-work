import W402Final
import BipartiteFour

namespace W402.Final

open SimpleGraph

/-- In the bipartite finite family up to order 21, four degree-two exceptions are permitted. -/
theorem bounded_bipartite_four_defects (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (color : V → Bool) (proper : ∀ {a b : V}, G.Adj a b → color a ≠ color b)
    (M : Finset V) (lower : 3 ≤ Fintype.card V) (upper : Fintype.card V ≤ 21)
    (small : M.card ≤ 4) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  W402.MarkedSaturation.bipartite_four_of_two
    (fun H _ D size => bounded_two_defects V H D lower upper size) G color proper M small floor ordinary

#print axioms bounded_bipartite_four_defects

end W402.Final
