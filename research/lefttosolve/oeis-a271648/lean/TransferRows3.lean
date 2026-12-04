import TransferOps

namespace OeisA271648.Transfer

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

/- Each decision checks four coordinates, independently in the kernel. -/
private theorem row3_local00 : ∀ o : Fin 4, RowOK (blockState (72+0) o) := by
  decide +kernel

private theorem row3_local01 : ∀ o : Fin 4, RowOK (blockState (72+1) o) := by
  decide +kernel

private theorem row3_local02 : ∀ o : Fin 4, RowOK (blockState (72+2) o) := by
  decide +kernel

private theorem row3_local03 : ∀ o : Fin 4, RowOK (blockState (72+3) o) := by
  decide +kernel

private theorem row3_local04 : ∀ o : Fin 4, RowOK (blockState (72+4) o) := by
  decide +kernel

private theorem row3_local05 : ∀ o : Fin 4, RowOK (blockState (72+5) o) := by
  decide +kernel

private theorem row3_local06 : ∀ o : Fin 4, RowOK (blockState (72+6) o) := by
  decide +kernel

private theorem row3_local07 : ∀ o : Fin 4, RowOK (blockState (72+7) o) := by
  decide +kernel

private theorem row3_local08 : ∀ o : Fin 4, RowOK (blockState (72+8) o) := by
  decide +kernel

private theorem row3_local09 : ∀ o : Fin 4, RowOK (blockState (72+9) o) := by
  decide +kernel

private theorem row3_local10 : ∀ o : Fin 4, RowOK (blockState (72+10) o) := by
  decide +kernel

private theorem row3_local11 : ∀ o : Fin 4, RowOK (blockState (72+11) o) := by
  decide +kernel

private theorem row3_local12 : ∀ o : Fin 4, RowOK (blockState (72+12) o) := by
  decide +kernel

private theorem row3_local13 : ∀ o : Fin 4, RowOK (blockState (72+13) o) := by
  decide +kernel

private theorem row3_local14 : ∀ o : Fin 4, RowOK (blockState (72+14) o) := by
  decide +kernel

private theorem row3_local15 : ∀ o : Fin 4, RowOK (blockState (72+15) o) := by
  decide +kernel

private theorem row3_local16 : ∀ o : Fin 4, RowOK (blockState (72+16) o) := by
  decide +kernel

private theorem row3_local17 : ∀ o : Fin 4, RowOK (blockState (72+17) o) := by
  decide +kernel

private theorem row3_local18 : ∀ o : Fin 4, RowOK (blockState (72+18) o) := by
  decide +kernel

private theorem row3_local19 : ∀ o : Fin 4, RowOK (blockState (72+19) o) := by
  decide +kernel

private theorem row3_local20 : ∀ o : Fin 4, RowOK (blockState (72+20) o) := by
  decide +kernel

private theorem row3_local21 : ∀ o : Fin 4, RowOK (blockState (72+21) o) := by
  decide +kernel

private theorem row3_local22 : ∀ o : Fin 4, RowOK (blockState (72+22) o) := by
  decide +kernel

private theorem row3_local23 : ∀ o : Fin 4, RowOK (blockState (72+23) o) := by
  decide +kernel

theorem checkedGroup3 (a : Fin 24) (o : Fin 4) : RowOK (blockState (72+a.val) o) := by
  fin_cases a
  · exact row3_local00 o
  · exact row3_local01 o
  · exact row3_local02 o
  · exact row3_local03 o
  · exact row3_local04 o
  · exact row3_local05 o
  · exact row3_local06 o
  · exact row3_local07 o
  · exact row3_local08 o
  · exact row3_local09 o
  · exact row3_local10 o
  · exact row3_local11 o
  · exact row3_local12 o
  · exact row3_local13 o
  · exact row3_local14 o
  · exact row3_local15 o
  · exact row3_local16 o
  · exact row3_local17 o
  · exact row3_local18 o
  · exact row3_local19 o
  · exact row3_local20 o
  · exact row3_local21 o
  · exact row3_local22 o
  · exact row3_local23 o

end OeisA271648.Transfer
