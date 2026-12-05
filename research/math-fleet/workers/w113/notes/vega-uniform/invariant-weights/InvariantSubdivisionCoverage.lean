import InvariantOriginalPartition
import InvariantSubdivisionGeometry

namespace VegaInvariantSubdivision.Real
open VegaInvariantSubdivision

theorem original_cover {P : (Fin 4 → ℝ) → Prop}
    (interpretLeaf : ∀ (c : Cell) (q : Choice), WellFormed c → verify c q = true →
      ∀ w, Contains c w → P w) (w : Fin 4 → ℝ) (pos : ∀ k, 0 ≤ w k)
    (norm : 4*w 0+4*w 1+w 2+4*w 3=1) : P w :=
  sound_of_leaf interpretLeaf originalPartition root_wellFormed w (root_contains w pos norm)

end VegaInvariantSubdivision.Real
#print axioms VegaInvariantSubdivision.Real.original_cover
