import TransferOps

namespace OeisA271648.Transfer

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

/- Each decision checks four coordinates, independently in the kernel. -/
private theorem row0_local00 : ∀ o : Fin 4, RowOK (blockState (0+0) o) := by
  decide +kernel

private theorem row0_local01 : ∀ o : Fin 4, RowOK (blockState (0+1) o) := by
  decide +kernel

private theorem row0_local02 : ∀ o : Fin 4, RowOK (blockState (0+2) o) := by
  decide +kernel

private theorem row0_local03 : ∀ o : Fin 4, RowOK (blockState (0+3) o) := by
  decide +kernel

private theorem row0_local04 : ∀ o : Fin 4, RowOK (blockState (0+4) o) := by
  decide +kernel

private theorem row0_local05 : ∀ o : Fin 4, RowOK (blockState (0+5) o) := by
  decide +kernel

private theorem row0_local06 : ∀ o : Fin 4, RowOK (blockState (0+6) o) := by
  decide +kernel

private theorem row0_local07 : ∀ o : Fin 4, RowOK (blockState (0+7) o) := by
  decide +kernel

private theorem row0_local08 : ∀ o : Fin 4, RowOK (blockState (0+8) o) := by
  decide +kernel

private theorem row0_local09 : ∀ o : Fin 4, RowOK (blockState (0+9) o) := by
  decide +kernel

private theorem row0_local10 : ∀ o : Fin 4, RowOK (blockState (0+10) o) := by
  decide +kernel

private theorem row0_local11 : ∀ o : Fin 4, RowOK (blockState (0+11) o) := by
  decide +kernel

private theorem row0_local12 : ∀ o : Fin 4, RowOK (blockState (0+12) o) := by
  decide +kernel

private theorem row0_local13 : ∀ o : Fin 4, RowOK (blockState (0+13) o) := by
  decide +kernel

private theorem row0_local14 : ∀ o : Fin 4, RowOK (blockState (0+14) o) := by
  decide +kernel

private theorem row0_local15 : ∀ o : Fin 4, RowOK (blockState (0+15) o) := by
  decide +kernel

private theorem row0_local16 : ∀ o : Fin 4, RowOK (blockState (0+16) o) := by
  decide +kernel

private theorem row0_local17 : ∀ o : Fin 4, RowOK (blockState (0+17) o) := by
  decide +kernel

private theorem row0_local18 : ∀ o : Fin 4, RowOK (blockState (0+18) o) := by
  decide +kernel

private theorem row0_local19 : ∀ o : Fin 4, RowOK (blockState (0+19) o) := by
  decide +kernel

private theorem row0_local20 : ∀ o : Fin 4, RowOK (blockState (0+20) o) := by
  decide +kernel

private theorem row0_local21 : ∀ o : Fin 4, RowOK (blockState (0+21) o) := by
  decide +kernel

private theorem row0_local22 : ∀ o : Fin 4, RowOK (blockState (0+22) o) := by
  decide +kernel

private theorem row0_local23 : ∀ o : Fin 4, RowOK (blockState (0+23) o) := by
  decide +kernel

theorem checkedGroup0 (a : Fin 24) (o : Fin 4) : RowOK (blockState (0+a.val) o) := by
  fin_cases a
  · exact row0_local00 o
  · exact row0_local01 o
  · exact row0_local02 o
  · exact row0_local03 o
  · exact row0_local04 o
  · exact row0_local05 o
  · exact row0_local06 o
  · exact row0_local07 o
  · exact row0_local08 o
  · exact row0_local09 o
  · exact row0_local10 o
  · exact row0_local11 o
  · exact row0_local12 o
  · exact row0_local13 o
  · exact row0_local14 o
  · exact row0_local15 o
  · exact row0_local16 o
  · exact row0_local17 o
  · exact row0_local18 o
  · exact row0_local19 o
  · exact row0_local20 o
  · exact row0_local21 o
  · exact row0_local22 o
  · exact row0_local23 o

end OeisA271648.Transfer
