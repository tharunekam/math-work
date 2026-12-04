/- SPDX-License-Identifier: Apache-2.0
The same individual W4 vertex values supply the graph's numerical samples
and all nine intrinsic gap comparisons on their complete physical runs.
-/
import W19ScheduleFacts
import W19PhysicalHeights
namespace W19ScheduledHeights
open Ordinal W19PhysicalPair W19FourLevelExtraction W19ScheduleFacts W19DecoratedEmission W19CanonicalSchedule
open W19PhysicalHeights W19PrunedGeometry

theorem scans {x y : W4} (s : Scheduled physicalCodes x y) :
    (scan 0 ((takeSide false s.ds).map tag)).1 = [4,4,2,3,4,3,2] ∧
    (scan 0 ((takeSide true s.ds).map tag)).1 = [4,4,1,1,1,1] := by
  constructor
  · rw [s.left,physicalCodes,tags_of_zip _ _ (height_range x)]
    exact scanned_A _ _ s.p.paintedA
  · rw [s.right,physicalCodes,tags_of_zip _ _ (height_range y)]
    exact scanned_B _ _ s.p.paintedB

theorem in_full (S : Set W4) (hS : typeLT S = α 4) :
    ∃ x ∈ S, ∃ y ∈ S, Nonempty (Scheduled physicalCodes x y) := by
  obtain ⟨x,hx,y,hy,⟨p⟩⟩ := full_pair S hS
  exact ⟨x,hx,y,hy,schedule p _ (fun w => (code_length w).symm)⟩
end W19ScheduledHeights
