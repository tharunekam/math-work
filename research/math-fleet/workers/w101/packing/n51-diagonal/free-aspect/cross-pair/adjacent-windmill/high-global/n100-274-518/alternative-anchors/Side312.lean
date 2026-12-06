import W101Tables

/-! A seven-panel square reconstructed from the raw coordinates in a4e4f9a893b4515ad60e26ccd7fe3466a738a10e. -/
namespace W101.Side312
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 10, 13, 15, 23, 25, 27, 28, 32, 36, 38, 48, 49, 57, 63, 64, 65, 69, 70, 72, 73, 74, 83, 91, 92, 98, 99}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 280, 183, true⟩
  | 10 => ⟨0, 265, 192, true⟩
  | 13 => ⟨0, 275, 192, true⟩
  | 15 => ⟨0, 265, 176, true⟩
  | 23 => ⟨0, 288, 183, false⟩
  | 25 => ⟨0, 255, 150, true⟩
  | 27 => ⟨0, 237, 176, false⟩
  | 28 => ⟨0, 99, 64, false⟩
  | 32 => ⟨0, 280, 150, true⟩
  | 36 => ⟨0, 275, 206, false⟩
  | 38 => ⟨0, 237, 203, true⟩
  | 48 => ⟨0, 124, 164, true⟩
  | 49 => ⟨0, 74, 164, false⟩
  | 57 => ⟨0, 255, 92, true⟩
  | 63 => ⟨0, 65, 0, true⟩
  | 64 => ⟨0, 0, 0, false⟩
  | 65 => ⟨0, 172, 176, true⟩
  | 69 => ⟨0, 243, 242, true⟩
  | 70 => ⟨0, 172, 242, false⟩
  | 72 => ⟨0, 99, 92, false⟩
  | 73 => ⟨0, 0, 239, false⟩
  | 74 => ⟨0, 0, 164, true⟩
  | 83 => ⟨0, 172, 92, true⟩
  | 91 => ⟨0, 221, 0, true⟩
  | 92 => ⟨0, 128, 0, false⟩
  | 98 => ⟨0, 74, 213, true⟩
  | 99 => ⟨0, 0, 64, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 312 312 := by
  apply W101Side28.packRows labels 99 155 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 312) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.Side312

#print axioms W101.Side312.tiles
