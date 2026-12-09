import TransferOps

namespace OeisA271648.Transfer

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

/- Each decision checks four coordinates, independently in the kernel. -/
private theorem row1_local00 : ∀ o : Fin 4, RowOK (blockState (24+0) o) := by
  decide +kernel

private theorem row1_local01 : ∀ o : Fin 4, RowOK (blockState (24+1) o) := by
  decide +kernel

private theorem row1_local02 : ∀ o : Fin 4, RowOK (blockState (24+2) o) := by
  decide +kernel

private theorem row1_local03 : ∀ o : Fin 4, RowOK (blockState (24+3) o) := by
  decide +kernel

private theorem row1_local04 : ∀ o : Fin 4, RowOK (blockState (24+4) o) := by
  decide +kernel

private theorem row1_local05 : ∀ o : Fin 4, RowOK (blockState (24+5) o) := by
  decide +kernel

private theorem row1_local06 : ∀ o : Fin 4, RowOK (blockState (24+6) o) := by
  decide +kernel

private theorem row1_local07 : ∀ o : Fin 4, RowOK (blockState (24+7) o) := by
  decide +kernel

private theorem row1_local08 : ∀ o : Fin 4, RowOK (blockState (24+8) o) := by
  decide +kernel

private theorem row1_local09 : ∀ o : Fin 4, RowOK (blockState (24+9) o) := by
  decide +kernel

private theorem row1_local10 : ∀ o : Fin 4, RowOK (blockState (24+10) o) := by
  decide +kernel

private theorem row1_local11 : ∀ o : Fin 4, RowOK (blockState (24+11) o) := by
  decide +kernel

private theorem row1_local12 : ∀ o : Fin 4, RowOK (blockState (24+12) o) := by
  decide +kernel

private theorem row1_local13 : ∀ o : Fin 4, RowOK (blockState (24+13) o) := by
  decide +kernel

private theorem row1_local14 : ∀ o : Fin 4, RowOK (blockState (24+14) o) := by
  decide +kernel

private theorem row1_local15 : ∀ o : Fin 4, RowOK (blockState (24+15) o) := by
  decide +kernel

private theorem row1_local16 : ∀ o : Fin 4, RowOK (blockState (24+16) o) := by
  decide +kernel

private theorem row1_local17 : ∀ o : Fin 4, RowOK (blockState (24+17) o) := by
  decide +kernel

private theorem row1_local18 : ∀ o : Fin 4, RowOK (blockState (24+18) o) := by
  decide +kernel

private theorem row1_local19 : ∀ o : Fin 4, RowOK (blockState (24+19) o) := by
  decide +kernel

private theorem row1_local20 : ∀ o : Fin 4, RowOK (blockState (24+20) o) := by
  decide +kernel

private theorem row1_local21 : ∀ o : Fin 4, RowOK (blockState (24+21) o) := by
  decide +kernel

private theorem row1_local22 : ∀ o : Fin 4, RowOK (blockState (24+22) o) := by
  decide +kernel

private theorem row1_local23 : ∀ o : Fin 4, RowOK (blockState (24+23) o) := by
  decide +kernel

theorem checkedGroup1 (a : Fin 24) (o : Fin 4) : RowOK (blockState (24+a.val) o) := by
  fin_cases a
  · exact row1_local00 o
  · exact row1_local01 o
  · exact row1_local02 o
  · exact row1_local03 o
  · exact row1_local04 o
  · exact row1_local05 o
  · exact row1_local06 o
  · exact row1_local07 o
  · exact row1_local08 o
  · exact row1_local09 o
  · exact row1_local10 o
  · exact row1_local11 o
  · exact row1_local12 o
  · exact row1_local13 o
  · exact row1_local14 o
  · exact row1_local15 o
  · exact row1_local16 o
  · exact row1_local17 o
  · exact row1_local18 o
  · exact row1_local19 o
  · exact row1_local20 o
  · exact row1_local21 o
  · exact row1_local22 o
  · exact row1_local23 o

end OeisA271648.Transfer
