import PackedRowPairs
import PinGraph
import Pair1146
namespace Green14Packed.Sweep.RowExclusions.Compact1146
open Green14Packed.Sweep.Iteration
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def base := Witness1146.pins
def row := List.ofFn (fun j : Fin 15 => 57+j.val*3)
def before := graphFromPins base
def after := updateGraph (blueFromPins base) ((1 <<< 218)-1) before geometricThirds row
theorem initial : before 80 = 0x1000000000000001000000041040008041049001200040000001000 := by decide +kernel
theorem advanced : after 80 = 0x1000000000000001000000041040008041849001200040000001000 := by decide +kernel
theorem partners {c : Nat → Bool} (nr : NoRedTriples c) (nb : NoBlueRuns c) (pinned : agrees c base)
    (q : Nat) (included : (0x1000000000000001000000041040008041849001200040000001000 : Nat).testBit q = true) : Incompatible c 80 q := by
  have valid := updateGraph_sound (blueFromPins_sound base pinned) (graphFromPins_sound nr base pinned)
      (geometricThirds_sound nr) (progression_row_red nb 57 3 (by decide) (by decide))
      80 q (boardMask := (1 <<< 218)-1)
  apply valid
  change (after 80).testBit q = true
  rw [advanced]
  exact included
#print axioms partners
end Green14Packed.Sweep.RowExclusions.Compact1146
