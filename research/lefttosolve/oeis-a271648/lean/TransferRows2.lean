import TransferOps

namespace OeisA271648.Transfer

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

/- Each decision checks four coordinates, independently in the kernel. -/
private theorem row2_local00 : ∀ o : Fin 4, RowOK (blockState (48+0) o) := by
  decide +kernel

private theorem row2_local01 : ∀ o : Fin 4, RowOK (blockState (48+1) o) := by
  decide +kernel

private theorem row2_local02 : ∀ o : Fin 4, RowOK (blockState (48+2) o) := by
  decide +kernel

private theorem row2_local03 : ∀ o : Fin 4, RowOK (blockState (48+3) o) := by
  decide +kernel

private theorem row2_local04 : ∀ o : Fin 4, RowOK (blockState (48+4) o) := by
  decide +kernel

private theorem row2_local05 : ∀ o : Fin 4, RowOK (blockState (48+5) o) := by
  decide +kernel

private theorem row2_local06 : ∀ o : Fin 4, RowOK (blockState (48+6) o) := by
  decide +kernel

private theorem row2_local07 : ∀ o : Fin 4, RowOK (blockState (48+7) o) := by
  decide +kernel

private theorem row2_local08 : ∀ o : Fin 4, RowOK (blockState (48+8) o) := by
  decide +kernel

private theorem row2_local09 : ∀ o : Fin 4, RowOK (blockState (48+9) o) := by
  decide +kernel

private theorem row2_local10 : ∀ o : Fin 4, RowOK (blockState (48+10) o) := by
  decide +kernel

private theorem row2_local11 : ∀ o : Fin 4, RowOK (blockState (48+11) o) := by
  decide +kernel

private theorem row2_local12 : ∀ o : Fin 4, RowOK (blockState (48+12) o) := by
  decide +kernel

private theorem row2_local13 : ∀ o : Fin 4, RowOK (blockState (48+13) o) := by
  decide +kernel

private theorem row2_local14 : ∀ o : Fin 4, RowOK (blockState (48+14) o) := by
  decide +kernel

private theorem row2_local15 : ∀ o : Fin 4, RowOK (blockState (48+15) o) := by
  decide +kernel

private theorem row2_local16 : ∀ o : Fin 4, RowOK (blockState (48+16) o) := by
  decide +kernel

private theorem row2_local17 : ∀ o : Fin 4, RowOK (blockState (48+17) o) := by
  decide +kernel

private theorem row2_local18 : ∀ o : Fin 4, RowOK (blockState (48+18) o) := by
  decide +kernel

private theorem row2_local19 : ∀ o : Fin 4, RowOK (blockState (48+19) o) := by
  decide +kernel

private theorem row2_local20 : ∀ o : Fin 4, RowOK (blockState (48+20) o) := by
  decide +kernel

private theorem row2_local21 : ∀ o : Fin 4, RowOK (blockState (48+21) o) := by
  decide +kernel

private theorem row2_local22 : ∀ o : Fin 4, RowOK (blockState (48+22) o) := by
  decide +kernel

private theorem row2_local23 : ∀ o : Fin 4, RowOK (blockState (48+23) o) := by
  decide +kernel

theorem checkedGroup2 (a : Fin 24) (o : Fin 4) : RowOK (blockState (48+a.val) o) := by
  fin_cases a
  · exact row2_local00 o
  · exact row2_local01 o
  · exact row2_local02 o
  · exact row2_local03 o
  · exact row2_local04 o
  · exact row2_local05 o
  · exact row2_local06 o
  · exact row2_local07 o
  · exact row2_local08 o
  · exact row2_local09 o
  · exact row2_local10 o
  · exact row2_local11 o
  · exact row2_local12 o
  · exact row2_local13 o
  · exact row2_local14 o
  · exact row2_local15 o
  · exact row2_local16 o
  · exact row2_local17 o
  · exact row2_local18 o
  · exact row2_local19 o
  · exact row2_local20 o
  · exact row2_local21 o
  · exact row2_local22 o
  · exact row2_local23 o

end OeisA271648.Transfer
