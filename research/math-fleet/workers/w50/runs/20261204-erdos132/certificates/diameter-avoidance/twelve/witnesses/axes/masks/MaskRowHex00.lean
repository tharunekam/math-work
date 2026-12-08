module
prelude
public import CappedAxisMasks
import all CappedAxisMasks
import all CappedSparseRows
import all FourCoefficient
@[expose] public section
namespace Erdos132.CappedAxisMasks.MaskRowHex00
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem cell0 : agrees .hex 0 0 = true := by decide +kernel
private theorem cell1 : agrees .hex 0 1 = true := by decide +kernel
private theorem cell2 : agrees .hex 0 2 = true := by decide +kernel
private theorem cell3 : agrees .hex 0 3 = true := by decide +kernel
private theorem cell4 : agrees .hex 0 4 = true := by decide +kernel
private theorem cell5 : agrees .hex 0 5 = true := by decide +kernel
private theorem cell6 : agrees .hex 0 6 = true := by decide +kernel
private theorem cell7 : agrees .hex 0 7 = true := by decide +kernel
private theorem cell8 : agrees .hex 0 8 = true := by decide +kernel
private theorem cell9 : agrees .hex 0 9 = true := by decide +kernel
private theorem cell10 : agrees .hex 0 10 = true := by decide +kernel
private theorem cell11 : agrees .hex 0 11 = true := by decide +kernel
private theorem cell12 : agrees .hex 0 12 = true := by decide +kernel
private theorem cell13 : agrees .hex 0 13 = true := by decide +kernel
private theorem cell14 : agrees .hex 0 14 = true := by decide +kernel
theorem checked (b : Fin 15) : agrees .hex 0 b.val = true := by
  rcases b with ⟨b,hb⟩
  match b, hb with
  | 0, _ => exact cell0
  | 1, _ => exact cell1
  | 2, _ => exact cell2
  | 3, _ => exact cell3
  | 4, _ => exact cell4
  | 5, _ => exact cell5
  | 6, _ => exact cell6
  | 7, _ => exact cell7
  | 8, _ => exact cell8
  | 9, _ => exact cell9
  | 10, _ => exact cell10
  | 11, _ => exact cell11
  | 12, _ => exact cell12
  | 13, _ => exact cell13
  | 14, _ => exact cell14
  | k+15, h => omega
end Erdos132.CappedAxisMasks.MaskRowHex00
#print axioms Erdos132.CappedAxisMasks.MaskRowHex00.checked
