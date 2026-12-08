module
prelude
public import CappedAxisMasks
import MaskRowHept00
import MaskRowHept01
import MaskRowHept02
import MaskRowHept03
import MaskRowHept04
import MaskRowHept05
import MaskRowHept06
import MaskRowHept07
import MaskRowHept08
import MaskRowHept09
import MaskRowHept10
import MaskRowHept11
import MaskRowHept12
import MaskRowHept13
import MaskRowHept14
import MaskRowHept15
import MaskRowHept16
import MaskRowHept17
import MaskRowHept18
import MaskRowHept19
import MaskRowHept20
import MaskRowHex00
import MaskRowHex01
import MaskRowHex02
import MaskRowHex03
import MaskRowHex04
import MaskRowHex05
import MaskRowHex06
import MaskRowHex07
import MaskRowHex08
import MaskRowHex09
import MaskRowHex10
import MaskRowHex11
import MaskRowHex12
import MaskRowHex13
import MaskRowHex14

@[expose] public section

namespace Erdos132.CappedAxisMasks
theorem hex_entries (a b : Fin 15) : agrees .hex a.val b.val = true := by
  rcases a with ⟨a,ha⟩
  match a, ha with
  | 0, _ => exact MaskRowHex00.checked b
  | 1, _ => exact MaskRowHex01.checked b
  | 2, _ => exact MaskRowHex02.checked b
  | 3, _ => exact MaskRowHex03.checked b
  | 4, _ => exact MaskRowHex04.checked b
  | 5, _ => exact MaskRowHex05.checked b
  | 6, _ => exact MaskRowHex06.checked b
  | 7, _ => exact MaskRowHex07.checked b
  | 8, _ => exact MaskRowHex08.checked b
  | 9, _ => exact MaskRowHex09.checked b
  | 10, _ => exact MaskRowHex10.checked b
  | 11, _ => exact MaskRowHex11.checked b
  | 12, _ => exact MaskRowHex12.checked b
  | 13, _ => exact MaskRowHex13.checked b
  | 14, _ => exact MaskRowHex14.checked b
  | k+15, h => omega
theorem hept_entries (a b : Fin 21) : agrees .hept a.val b.val = true := by
  rcases a with ⟨a,ha⟩
  match a, ha with
  | 0, _ => exact MaskRowHept00.checked b
  | 1, _ => exact MaskRowHept01.checked b
  | 2, _ => exact MaskRowHept02.checked b
  | 3, _ => exact MaskRowHept03.checked b
  | 4, _ => exact MaskRowHept04.checked b
  | 5, _ => exact MaskRowHept05.checked b
  | 6, _ => exact MaskRowHept06.checked b
  | 7, _ => exact MaskRowHept07.checked b
  | 8, _ => exact MaskRowHept08.checked b
  | 9, _ => exact MaskRowHept09.checked b
  | 10, _ => exact MaskRowHept10.checked b
  | 11, _ => exact MaskRowHept11.checked b
  | 12, _ => exact MaskRowHept12.checked b
  | 13, _ => exact MaskRowHept13.checked b
  | 14, _ => exact MaskRowHept14.checked b
  | 15, _ => exact MaskRowHept15.checked b
  | 16, _ => exact MaskRowHept16.checked b
  | 17, _ => exact MaskRowHept17.checked b
  | 18, _ => exact MaskRowHept18.checked b
  | 19, _ => exact MaskRowHept19.checked b
  | 20, _ => exact MaskRowHept20.checked b
  | k+21, h => omega
theorem hex_parallel (a b : Fin 15) :
    parallel .hex (pair .hex a.val).1 (pair .hex a.val).2
        (pair .hex b.val).1 (pair .hex b.val).2 ↔ bit .hex a.val b.val = true :=
  sound .hex a.val b.val (hex_entries a b)

theorem hept_parallel (a b : Fin 21) :
    parallel .hept (pair .hept a.val).1 (pair .hept a.val).2
        (pair .hept b.val).1 (pair .hept b.val).2 ↔ bit .hept a.val b.val = true :=
  sound .hept a.val b.val (hept_entries a b)

end Erdos132.CappedAxisMasks
#print axioms Erdos132.CappedAxisMasks.hex_parallel
#print axioms Erdos132.CappedAxisMasks.hept_parallel
