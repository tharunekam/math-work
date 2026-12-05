import VectorRows
import Parallel1146
namespace Green14Packed.Sweep.Iteration.Parallel1146
set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected_by_geometry :
    advance w (fun _ => mask) 5 initial (fun s => highestMark w (vectorRows w s)) = splitMask := by
  decide +kernel

theorem closed_without_split_hints :
    parallelReject w (fun _ => mask) (vectorRows w) 5 1 initial = true := by decide +kernel

theorem dynamically_refuted {l : Nat} (hl : l<w) {c : Nat → Bool}
    (nr : NoRedTriples c) (nb : NoBlueRuns c) : ¬ Realizes w l c initial :=
  vectorRows_sound hl nr nb _ _ _ _ closed_without_split_hints
#print axioms dynamically_refuted
end Green14Packed.Sweep.Iteration.Parallel1146
