/-
SPDX-License-Identifier: Apache-2.0

The wire heights of the four-level word graph are intrinsic to the
original word. Marking a particular program execution recovers the two
prescribed profiles by max-scanning those pre-existing heights.
-/
import W19GeometryLaws
import W19FourLevelExtraction

namespace W19PhysicalHeights
open W19FreedomProgram W19MarkedForest W19FourLevelExtraction W19PrunedGeometry W19GeometryLaws

abbrev g4 : Geometry m4 := wordGeometry (wordGeometry (wordGeometry (wordGeometry leafGeometry)))

def physicalHeights (w : W4) : List ℕ := g4.gaps 4 w

def physicalCodes (w : W4) : List (Fin 4) := (physicalHeights w).map code

theorem physical_length (w : W4) : (physicalHeights w).length = (m4.raw w).length :=
  g4.length_eq 4 w

theorem code_length (w : W4) : (physicalCodes w).length = (m4.raw w).length := by
  simp only [physicalCodes,List.length_map,physical_length]

theorem height_range (w : W4) : ∀ g ∈ physicalHeights w, 1 ≤ g ∧ g ≤ 4 :=
  g4.bounds (by decide) (by decide)

theorem decoded_codes (w : W4) : (physicalCodes w).map (fun c => c.val+1) = physicalHeights w := by
  rw [physicalCodes,List.map_map]
  exact List.map_congr_left (fun g hg => decode_code (height_range w g hg).1 (height_range w g hg).2) |>.trans (List.map_id _)

theorem scanned_A (w : W4) (ts : List Token) (hp : m4.paint w ts (some shapeA)) :
    (scan 0 (tagged (physicalHeights w) ts)).1 = [4,4,2,3,4,3,2] :=
  (g4.marked hp 4 0 (by decide)).1

theorem scanned_B (w : W4) (ts : List Token) (hp : m4.paint w ts (some shapeB)) :
    (scan 0 (tagged (physicalHeights w) ts)).1 = [4,4,1,1,1,1] :=
  (g4.marked hp 4 0 (by decide)).1

end W19PhysicalHeights
