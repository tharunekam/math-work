module
prelude
public import CappedAxisMasks
import all CappedAxisMasks
import all CappedSparseRows
import all FourCoefficient
@[expose] public section
namespace Erdos132.CappedAxisMasks.MaskRowHept16
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem cell0 : agrees .hept 16 0 = true := by decide +kernel
private theorem cell1 : agrees .hept 16 1 = true := by decide +kernel
private theorem cell2 : agrees .hept 16 2 = true := by decide +kernel
private theorem cell3 : agrees .hept 16 3 = true := by decide +kernel
private theorem cell4 : agrees .hept 16 4 = true := by decide +kernel
private theorem cell5 : agrees .hept 16 5 = true := by decide +kernel
private theorem cell6 : agrees .hept 16 6 = true := by decide +kernel
private theorem cell7 : agrees .hept 16 7 = true := by decide +kernel
private theorem cell8 : agrees .hept 16 8 = true := by decide +kernel
private theorem cell9 : agrees .hept 16 9 = true := by decide +kernel
private theorem cell10 : agrees .hept 16 10 = true := by decide +kernel
private theorem cell11 : agrees .hept 16 11 = true := by decide +kernel
private theorem cell12 : agrees .hept 16 12 = true := by decide +kernel
private theorem cell13 : agrees .hept 16 13 = true := by decide +kernel
private theorem cell14 : agrees .hept 16 14 = true := by decide +kernel
private theorem cell15 : agrees .hept 16 15 = true := by decide +kernel
private theorem cell16 : agrees .hept 16 16 = true := by decide +kernel
private theorem cell17 : agrees .hept 16 17 = true := by decide +kernel
private theorem cell18 : agrees .hept 16 18 = true := by decide +kernel
private theorem cell19 : agrees .hept 16 19 = true := by decide +kernel
private theorem cell20 : agrees .hept 16 20 = true := by decide +kernel
theorem checked (b : Fin 21) : agrees .hept 16 b.val = true := by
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
  | 15, _ => exact cell15
  | 16, _ => exact cell16
  | 17, _ => exact cell17
  | 18, _ => exact cell18
  | 19, _ => exact cell19
  | 20, _ => exact cell20
  | k+21, h => omega
end Erdos132.CappedAxisMasks.MaskRowHept16
#print axioms Erdos132.CappedAxisMasks.MaskRowHept16.checked
