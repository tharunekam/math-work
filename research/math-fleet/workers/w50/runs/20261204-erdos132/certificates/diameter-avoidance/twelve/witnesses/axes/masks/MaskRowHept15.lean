module
prelude
public import CappedAxisMasks
import all CappedAxisMasks
import all CappedSparseRows
import all FourCoefficient
@[expose] public section
namespace Erdos132.CappedAxisMasks.MaskRowHept15
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem cell0 : agrees .hept 15 0 = true := by decide +kernel
private theorem cell1 : agrees .hept 15 1 = true := by decide +kernel
private theorem cell2 : agrees .hept 15 2 = true := by decide +kernel
private theorem cell3 : agrees .hept 15 3 = true := by decide +kernel
private theorem cell4 : agrees .hept 15 4 = true := by decide +kernel
private theorem cell5 : agrees .hept 15 5 = true := by decide +kernel
private theorem cell6 : agrees .hept 15 6 = true := by decide +kernel
private theorem cell7 : agrees .hept 15 7 = true := by decide +kernel
private theorem cell8 : agrees .hept 15 8 = true := by decide +kernel
private theorem cell9 : agrees .hept 15 9 = true := by decide +kernel
private theorem cell10 : agrees .hept 15 10 = true := by decide +kernel
private theorem cell11 : agrees .hept 15 11 = true := by decide +kernel
private theorem cell12 : agrees .hept 15 12 = true := by decide +kernel
private theorem cell13 : agrees .hept 15 13 = true := by decide +kernel
private theorem cell14 : agrees .hept 15 14 = true := by decide +kernel
private theorem cell15 : agrees .hept 15 15 = true := by decide +kernel
private theorem cell16 : agrees .hept 15 16 = true := by decide +kernel
private theorem cell17 : agrees .hept 15 17 = true := by decide +kernel
private theorem cell18 : agrees .hept 15 18 = true := by decide +kernel
private theorem cell19 : agrees .hept 15 19 = true := by decide +kernel
private theorem cell20 : agrees .hept 15 20 = true := by decide +kernel
theorem checked (b : Fin 21) : agrees .hept 15 b.val = true := by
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
end Erdos132.CappedAxisMasks.MaskRowHept15
#print axioms Erdos132.CappedAxisMasks.MaskRowHept15.checked
