import W868Draft.NeighborhoodDeletion
import W868Draft.FiniteRamseyCompactness

namespace W868

open SimpleGraph

/-- Extend an anticomplete packing by a finite block outside the closed
neighborhoods of a continuum-sized list of previously used vertices. -/
theorem finite_ramsey_set_away {I V : Type*} (G : SimpleGraph V) (free : G.CliqueFree 4)
    (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G)
    (center : I → V) (code : I ↪ (ℕ → Bool)) (k : ℕ) :
    let R := outsideClosedNeighborhoods G center
    ∃ s : Finset R, ∀ c : Sym2 s → Fin (k + 1),
      ∃ x y z : s, RamseyTriangle ((G.induce R).induce (s : Set R)) c x y z :=
  finite_ramsey_induced _ (outside_closed_neighborhoods_ramsey G free hard center code) k

end W868

#print axioms W868.finite_ramsey_set_away
