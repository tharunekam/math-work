import Vega16SupportLift
import BispoMapWeighted

/-! Bind the double-apex maps to the already checked original Vega16 graph. -/

namespace Vega16BispoOriginal
open scoped Classical

theorem same_edge (u v : Fin 16) :
    Vega16Weighted.edge u v = VegaBispoMaps.edge u v := rfl

theorem eleven_original_maps (k : Fin 11) (u v : Fin 16)
    (left : VegaBispoMaps.inside k u = true) (right : VegaBispoMaps.inside k v = true)
    (edge : Vega16Weighted.edge u v = true) :
    VegaBispoMaps.targetEdge (VegaBispoMaps.image k u) (VegaBispoMaps.image k v) = true := by
  apply VegaBispoMaps.original_edges k u v left right
  simpa only [same_edge] using edge

theorem physical_half_of_Bispo (target : VegaBispoMaps.TargetSparse)
    (k : Fin 11) (w : Fin 16 → ℝ) (pos : ∀ v, 0 ≤ w v)
    (norm : (∑ v, w v) = 1) (off : ∀ v, VegaBispoMaps.inside k v = false → w v = 0) :
    ∃ s : Fin 16 → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧ (∑ v, s v) = 1/2 ∧
      25*(∑ u : Fin 16, ∑ v : Fin 16, if Vega16Weighted.edge u v = true then s u*s v else 0) ≤ 1 := by
  simpa only [same_edge] using VegaBispoMaps.weighted_half_of_Bispo target k w pos norm off

end Vega16BispoOriginal
#print axioms Vega16BispoOriginal.same_edge
#print axioms Vega16BispoOriginal.eleven_original_maps
#print axioms Vega16BispoOriginal.physical_half_of_Bispo
