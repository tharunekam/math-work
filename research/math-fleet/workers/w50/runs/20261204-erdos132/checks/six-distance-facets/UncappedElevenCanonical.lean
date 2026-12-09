import UncappedSparseSevenComplete
import UncappedSparseSixComplete
import UncappedElevenResolveAnchors

namespace Erdos132.UncappedEleven
open Finset
open Erdos132.ScarceColourCover (Plane)
open OMA.S_erdos_132 (rareDistances)

theorem eleven_rare_distances (A : Finset Plane) (size : A.card=11) : 2≤(rareDistances A).card := by
  apply resolve_anchors A size
  · intro small B sub nr few
    exact Erdos132.SevenPinGeometry.rare_at_any_sparse_seven size small sub nr few
  · intro small dense B sub nr few
    exact Erdos132.SixPinMeasurements.rare_at_any_sparse_six size small dense sub nr few

end Erdos132.UncappedEleven
#print axioms Erdos132.UncappedEleven.eleven_rare_distances
