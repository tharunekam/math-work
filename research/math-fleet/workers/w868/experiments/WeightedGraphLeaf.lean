import W868Draft.WeightedIndependent
import W868Draft.DirectDegreeLeaf

namespace W868.GraphLeaves

open W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles Std.Sat

/-- The positive independent-set cut includes four-vertex sets when their
minimum degree is at least five, and five-vertex sets at minimum degree four. -/
theorem weighted_independence_leaf {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (p : Profile) (numbering : ∀ (x y : Fin n) b, prescribed p x y = some b →
      (G.Adj x y ↔ b=true)) (free : G.CliqueFree 4) (cap : Nat.card G.edgeSet ≤ 28)
    (hard : ¬ G.Colorable 4) (d : Nat) (low : ∀ x, d ≤ Nat.card (G.neighborSet x))
    (c : Clause) (S : Finset (Fin n)) (heavy : 20 ≤ d*S.card)
    (cover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → prescribed p x y = some false ∨
      (edgeNumber n x y,true) ∈ c) : CNF.Clause.eval (edgeValue G) c = true := by
  classical
  by_contra bad
  have indep (x : Fin n) (hx : x ∈ S) (y : Fin n) (hy : y ∈ S) (adj : G.Adj x y) : False := by
    rcases cover x hx y hy adj.ne with no | listed
    · exact Bool.noConfusion ((numbering x y false no).mp adj)
    · have bit := (matrix_edge w G x y adj.ne).mpr adj
      change edgeValue G (edgeNumber n x y) = true at bit
      exact bad (List.any_eq_true.mpr ⟨(_,true),listed,by simp [bit]⟩)
  have limit := W868.IndependentDeletion.weighted_independent G S free cap hard indep d (fun x _ => low x)
  omega

end W868.GraphLeaves

#print axioms W868.GraphLeaves.weighted_independence_leaf
