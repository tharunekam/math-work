import W101Tables

/-! A seven-panel square reconstructed from the raw coordinates in a057b3eee5193e6f5831b6b6d5b03d7a71b9d69a. -/
namespace W101.Side200
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {10, 11, 15, 16, 18, 19, 31, 32, 35, 36, 37, 39, 40, 45, 57, 58, 59, 69, 70, 84}

private def row : ℕ → Entry 0
  | 10 => ⟨0, 50, 59, true⟩
  | 11 => ⟨0, 38, 59, false⟩
  | 15 => ⟨0, 120, 185, false⟩
  | 16 => ⟨0, 120, 168, true⟩
  | 18 => ⟨0, 20, 59, true⟩
  | 19 => ⟨0, 0, 59, false⟩
  | 31 => ⟨0, 169, 168, true⟩
  | 32 => ⟨0, 136, 168, false⟩
  | 35 => ⟨0, 84, 165, false⟩
  | 36 => ⟨0, 84, 128, true⟩
  | 37 => ⟨0, 0, 78, false⟩
  | 39 => ⟨0, 161, 128, true⟩
  | 40 => ⟨0, 120, 128, false⟩
  | 45 => ⟨0, 38, 70, false⟩
  | 57 => ⟨0, 143, 70, true⟩
  | 58 => ⟨0, 84, 70, false⟩
  | 59 => ⟨0, 0, 0, false⟩
  | 69 => ⟨0, 131, 0, true⟩
  | 70 => ⟨0, 60, 0, false⟩
  | 84 => ⟨0, 0, 115, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 200 200 := by
  apply W101Side28.packRows labels 84 99 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 200) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.Side200

#print axioms W101.Side200.tiles
