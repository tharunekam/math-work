import Vega13SparseHalfOfMap
import H1Complete
import W110Whole

namespace Vega13Weighted
theorem allWeights : AllWeightings :=
  allWeightsOfCases W113Vega13.pentagonLightVega13 W110Vega13.pentagonHeavy
theorem sparseHalfForEveryMap {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 0 < Fintype.card V)
    (φ : V → Fin 5 ⊕ Fin 8) (hφ : ∀ x y, G.Adj x y → OriginalAdj (φ x) (φ y)) :
    ∃ S : Set V, 2*S.ncard+1 ≥ Fintype.card V ∧
      50*(G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 :=
  sparseHalfOfMap allWeights G hn φ hφ
end Vega13Weighted

#print axioms Vega13Weighted.allWeights
#print axioms Vega13Weighted.sparseHalfForEveryMap
