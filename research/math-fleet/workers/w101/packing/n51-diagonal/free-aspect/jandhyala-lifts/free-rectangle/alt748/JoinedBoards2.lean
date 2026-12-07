import W101Tables

/-! Square tilings from the coordinate archive fbe71daa473e3592b51baa5053a1ccfdb51f1d6d. -/

namespace W101.JoinedFrame.Board_c02848a00c4000c008
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {4, 15, 16, 31, 35, 36, 46, 48, 52, 55, 60, 62, 71, 72}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 127, 124, false⟩
  | 15 => ⟨0, 134, 47, true⟩
  | 16 => ⟨0, 132, 63, false⟩
  | 31 => ⟨0, 149, 47, true⟩
  | 35 => ⟨0, 0, 144, true⟩
  | 36 => ⟨0, 35, 144, false⟩
  | 46 => ⟨0, 134, 0, true⟩
  | 48 => ⟨0, 132, 79, true⟩
  | 52 => ⟨0, 127, 128, false⟩
  | 55 => ⟨0, 72, 124, true⟩
  | 60 => ⟨0, 72, 63, true⟩
  | 62 => ⟨0, 72, 0, true⟩
  | 71 => ⟨0, 0, 73, false⟩
  | 72 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 180 180 := by
  apply W101Side28.packRows labels 72 89 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 180) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c02848a00c4000c008

#print axioms W101.JoinedFrame.Board_c02848a00c4000c008.tiles

namespace W101.JoinedFrame.Board_c02884a00c4000c004
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {3, 15, 16, 31, 35, 36, 46, 48, 51, 56, 60, 62, 71, 72}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 129, 124, true⟩
  | 15 => ⟨0, 134, 47, true⟩
  | 16 => ⟨0, 132, 63, false⟩
  | 31 => ⟨0, 149, 47, true⟩
  | 35 => ⟨0, 0, 144, true⟩
  | 36 => ⟨0, 35, 144, false⟩
  | 46 => ⟨0, 134, 0, true⟩
  | 48 => ⟨0, 132, 79, true⟩
  | 51 => ⟨0, 129, 128, true⟩
  | 56 => ⟨0, 72, 124, false⟩
  | 60 => ⟨0, 72, 63, true⟩
  | 62 => ⟨0, 72, 0, true⟩
  | 71 => ⟨0, 0, 73, false⟩
  | 72 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 180 180 := by
  apply W101Side28.packRows labels 72 89 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 180) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c02884a00c4000c004

#print axioms W101.JoinedFrame.Board_c02884a00c4000c004.tiles

namespace W101.JoinedFrame.Board_c11004088316a009202
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 10, 13, 16, 26, 28, 30, 31, 33, 37, 38, 44, 48, 55, 65, 69, 75, 76}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 157, 158, true⟩
  | 10 => ⟨0, 146, 124, false⟩
  | 13 => ⟨0, 146, 65, true⟩
  | 16 => ⟨0, 142, 49, false⟩
  | 26 => ⟨0, 131, 134, true⟩
  | 28 => ⟨0, 131, 161, true⟩
  | 30 => ⟨0, 159, 49, false⟩
  | 31 => ⟨0, 159, 158, true⟩
  | 33 => ⟨0, 157, 124, true⟩
  | 37 => ⟨0, 0, 152, true⟩
  | 38 => ⟨0, 37, 152, false⟩
  | 44 => ⟨0, 146, 79, true⟩
  | 48 => ⟨0, 142, 0, true⟩
  | 55 => ⟨0, 76, 134, true⟩
  | 65 => ⟨0, 76, 0, false⟩
  | 69 => ⟨0, 76, 65, false⟩
  | 75 => ⟨0, 0, 77, false⟩
  | 76 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 190 190 := by
  apply W101Side28.packRows labels 76 94 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 190) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c11004088316a009202

#print axioms W101.JoinedFrame.Board_c11004088316a009202.tiles

namespace W101.JoinedFrame.Board_1cb3a3c4
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {3, 7, 8, 9, 10, 14, 16, 17, 18, 21, 22, 24, 27, 28, 29}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 57, 34, true⟩
  | 7 => ⟨0, 50, 30, true⟩
  | 8 => ⟨0, 0, 66, false⟩
  | 9 => ⟨0, 0, 56, true⟩
  | 10 => ⟨0, 50, 38, true⟩
  | 14 => ⟨0, 60, 34, true⟩
  | 16 => ⟨0, 57, 18, false⟩
  | 17 => ⟨0, 57, 0, true⟩
  | 18 => ⟨0, 9, 56, false⟩
  | 21 => ⟨0, 28, 53, false⟩
  | 22 => ⟨0, 28, 30, true⟩
  | 24 => ⟨0, 50, 49, true⟩
  | 27 => ⟨0, 0, 0, false⟩
  | 28 => ⟨0, 0, 27, true⟩
  | 29 => ⟨0, 28, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 74 74 := by
  apply W101Side28.packRows labels 29 36 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 74) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_1cb3a3c4

#print axioms W101.JoinedFrame.Board_1cb3a3c4.tiles

namespace W101.JoinedFrame.Board_6eb823c2
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 7, 8, 9, 10, 14, 20, 21, 22, 24, 26, 27, 28, 30, 31}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 57, 55, true⟩
  | 7 => ⟨0, 60, 21, false⟩
  | 8 => ⟨0, 59, 28, false⟩
  | 9 => ⟨0, 0, 73, false⟩
  | 10 => ⟨0, 0, 62, true⟩
  | 14 => ⟨0, 68, 21, true⟩
  | 20 => ⟨0, 10, 62, false⟩
  | 21 => ⟨0, 60, 0, false⟩
  | 22 => ⟨0, 59, 36, false⟩
  | 24 => ⟨0, 57, 58, false⟩
  | 26 => ⟨0, 31, 55, true⟩
  | 27 => ⟨0, 31, 28, false⟩
  | 28 => ⟨0, 31, 0, false⟩
  | 30 => ⟨0, 0, 0, false⟩
  | 31 => ⟨0, 0, 30, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 82 82 := by
  apply W101Side28.packRows labels 31 40 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 82) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_6eb823c2

#print axioms W101.JoinedFrame.Board_6eb823c2.tiles

namespace W101.JoinedFrame.Board_36b6086c1
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {1, 7, 8, 10, 11, 16, 22, 23, 25, 26, 28, 30, 31, 33, 34}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 63, 62, true⟩
  | 7 => ⟨0, 66, 23, true⟩
  | 8 => ⟨0, 64, 31, false⟩
  | 10 => ⟨0, 0, 80, false⟩
  | 11 => ⟨0, 0, 68, true⟩
  | 16 => ⟨0, 73, 23, false⟩
  | 22 => ⟨0, 11, 68, false⟩
  | 23 => ⟨0, 66, 0, false⟩
  | 25 => ⟨0, 64, 39, false⟩
  | 26 => ⟨0, 63, 64, false⟩
  | 28 => ⟨0, 34, 62, false⟩
  | 30 => ⟨0, 34, 31, true⟩
  | 31 => ⟨0, 34, 0, false⟩
  | 33 => ⟨0, 0, 0, false⟩
  | 34 => ⟨0, 0, 33, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 90 90 := by
  apply W101Side28.packRows labels 34 44 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 90) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_36b6086c1

#print axioms W101.JoinedFrame.Board_36b6086c1.tiles
