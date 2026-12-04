/- SPDX-License-Identifier: Apache-2.0 -/
import W19ScheduledHeights
import W19ThirteenSerialization
namespace W19ScheduleAcceptance
open W19FourLevelExtraction W19FirstRunGraph W19FirstRunSemantics
open W19PhysicalHeights W19ScheduleFacts W19ThirteenSerialization W19CanonicalSchedule

/-- These are the same vertices and the same thirteen chunks: satisfying the
nine finite adjacent-height equations suffices for an edge of the actual graph. -/
theorem arc {height : W4 → List (Fin 4)} {x y : W4} (s : Scheduled height x y)
    (h : Nine (chunks s.ds)) : Arc (vertex height x) (vertex height y) := by
  apply to_arc s
  rw [serialize _ _ _ (owners s) (nonempty s)]
  exact nine_accept _ h
end W19ScheduleAcceptance
