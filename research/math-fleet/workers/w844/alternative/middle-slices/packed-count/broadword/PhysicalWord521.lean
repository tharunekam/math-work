module
public import PhysicalPlane521
public import WordMaskFast

@[expose] public section
namespace W844.PrefixPlanePilot
open W844.PackedWordLanes
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
noncomputable def row521 : PLift
    (W844.JoinedSlices.joined packedChunk 524286 mask521 32768 (-2997) pos521 neg521 =
      (-17484488 : Int)) := ⟨by decide +kernel⟩
end W844.PrefixPlanePilot
#print axioms W844.PrefixPlanePilot.row521
