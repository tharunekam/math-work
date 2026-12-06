import W101Tables

/-! Square tilings from the coordinate archive fbe71daa473e3592b51baa5053a1ccfdb51f1d6d. -/

namespace W101.JoinedFrame.Board_3000000010208106181081820
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {6, 12, 13, 20, 25, 32, 33, 38, 39, 45, 52, 58, 65, 97, 98}

private def row : ℕ → Entry 0
  | 6 => ⟨0, 53, 144, false⟩
  | 12 => ⟨0, 60, 124, false⟩
  | 13 => ⟨0, 60, 136, true⟩
  | 20 => ⟨0, 39, 124, false⟩
  | 25 => ⟨0, 73, 124, true⟩
  | 32 => ⟨0, 0, 0, false⟩
  | 33 => ⟨0, 0, 32, true⟩
  | 38 => ⟨0, 0, 66, false⟩
  | 39 => ⟨0, 0, 104, true⟩
  | 45 => ⟨0, 53, 150, true⟩
  | 52 => ⟨0, 0, 144, false⟩
  | 58 => ⟨0, 39, 66, false⟩
  | 65 => ⟨0, 33, 0, true⟩
  | 97 => ⟨0, 98, 99, false⟩
  | 98 => ⟨0, 98, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 196 196 := by
  apply W101Side28.packRows labels 98 97 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 196) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_3000000010208106181081820

#print axioms W101.JoinedFrame.Board_3000000010208106181081820.tiles

namespace W101.JoinedFrame.Board_18000000082041060c1041840
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {7, 12, 13, 19, 25, 31, 32, 38, 39, 45, 51, 58, 64, 96, 97}

private def row : ℕ → Entry 0
  | 7 => ⟨0, 51, 142, false⟩
  | 12 => ⟨0, 59, 123, false⟩
  | 13 => ⟨0, 59, 135, true⟩
  | 19 => ⟨0, 39, 123, false⟩
  | 25 => ⟨0, 72, 123, true⟩
  | 31 => ⟨0, 0, 0, false⟩
  | 32 => ⟨0, 0, 31, true⟩
  | 38 => ⟨0, 0, 64, false⟩
  | 39 => ⟨0, 0, 102, true⟩
  | 45 => ⟨0, 51, 149, false⟩
  | 51 => ⟨0, 0, 142, true⟩
  | 58 => ⟨0, 39, 64, true⟩
  | 64 => ⟨0, 32, 0, false⟩
  | 96 => ⟨0, 97, 98, false⟩
  | 97 => ⟨0, 97, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 194 194 := by
  apply W101Side28.packRows labels 97 96 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 194) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_18000000082041060c1041840

#print axioms W101.JoinedFrame.Board_18000000082041060c1041840.tiles
