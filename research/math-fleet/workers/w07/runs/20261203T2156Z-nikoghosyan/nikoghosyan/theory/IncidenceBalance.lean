import PivotData

namespace W07Niko.Spreading

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {base : I → V}

/-- The same adjacency pairs are counted from each active first vertex and
from each trivial base. The parent uses the equality to cancel the excess
term in the trivial endpoints' degree bound. -/
theorem incidence_balance [Fintype I] [DecidableEq I] (S : Spreading G base)
    (activeIndices : Finset I)
    (ha : ∀ i, i ∈ activeIndices ↔ (S.leg i).path.length ≠ 0) :
    (∑ i ∈ activeIndices, (S.trivialRows i).card) =
      ∑ j ∈ Finset.univ \ activeIndices, (S.incidentLegs j).card := by
  classical
  let R : I → I → Prop := fun i j => G.Adj (base j) ((S.leg i).path.getVert 1)
  have rows (i : I) : S.trivialRows i = (Finset.univ \ activeIndices).bipartiteAbove R i := by
    ext j
    simp [mem_trivialRows, Finset.bipartiteAbove, ha, R, hub]
  have columns (j : I) : S.incidentLegs j = activeIndices.bipartiteBelow R j := by
    ext i
    simp [mem_incidentLegs, Finset.bipartiteBelow, ha, R]
  simp_rw [rows, columns]
  exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R _ _

end W07Niko.Spreading
