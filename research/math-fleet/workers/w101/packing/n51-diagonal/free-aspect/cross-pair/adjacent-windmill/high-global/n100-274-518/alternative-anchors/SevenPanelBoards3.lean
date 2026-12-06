import W101Tables

/-! Five explicit square dissections, with coordinates recovered in 50fe48c5477d8c7a5ff85b5395a451802a0d1456. -/

namespace W101.SevenPanelBoards.Board_8000400606021073005018380
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 9, 10, 16, 17, 25, 27, 37, 38, 41, 42, 43, 49, 54, 62, 63, 70, 71, 83, 100}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 79, 146, true⟩
  | 9 => ⟨0, 69, 146, false⟩
  | 10 => ⟨0, 50, 101, true⟩
  | 16 => ⟨0, 44, 112, true⟩
  | 17 => ⟨0, 69, 129, false⟩
  | 25 => ⟨0, 44, 129, true⟩
  | 27 => ⟨0, 60, 101, true⟩
  | 37 => ⟨0, 50, 63, true⟩
  | 38 => ⟨0, 87, 63, false⟩
  | 41 => ⟨0, 185, 184, true⟩
  | 42 => ⟨0, 142, 184, false⟩
  | 43 => ⟨0, 0, 112, false⟩
  | 49 => ⟨0, 0, 63, false⟩
  | 54 => ⟨0, 87, 101, false⟩
  | 62 => ⟨0, 64, 0, true⟩
  | 63 => ⟨0, 0, 0, false⟩
  | 70 => ⟨0, 72, 155, true⟩
  | 71 => ⟨0, 0, 155, false⟩
  | 83 => ⟨0, 142, 101, false⟩
  | 100 => ⟨0, 126, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 226 226 := by
  apply W101Side28.packRows labels 100 112 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 226) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_8000400606021073005018380

#print axioms W101.SevenPanelBoards.Board_8000400606021073005018380.tiles

namespace W101.SevenPanelBoards.Board_20101006060100408003280c2
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 7, 8, 16, 18, 21, 22, 36, 43, 53, 62, 63, 70, 71, 81, 89, 98}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 163, 202, true⟩
  | 7 => ⟨0, 174, 197, true⟩
  | 8 => ⟨0, 165, 197, false⟩
  | 16 => ⟨0, 165, 180, true⟩
  | 18 => ⟨0, 163, 205, true⟩
  | 21 => ⟨0, 142, 202, true⟩
  | 22 => ⟨0, 142, 180, false⟩
  | 36 => ⟨0, 89, 63, false⟩
  | 43 => ⟨0, 181, 180, true⟩
  | 53 => ⟨0, 89, 99, true⟩
  | 62 => ⟨0, 64, 0, true⟩
  | 63 => ⟨0, 0, 0, false⟩
  | 70 => ⟨0, 72, 153, true⟩
  | 71 => ⟨0, 0, 153, false⟩
  | 81 => ⟨0, 142, 99, false⟩
  | 89 => ⟨0, 0, 63, true⟩
  | 98 => ⟨0, 126, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 224 224 := by
  apply W101Side28.packRows labels 98 111 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 224) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_20101006060100408003280c2

#print axioms W101.SevenPanelBoards.Board_20101006060100408003280c2.tiles

namespace W101.SevenPanelBoards.Board_240700820833389a0d108
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {4, 9, 13, 15, 16, 22, 24, 25, 28, 32, 33, 34, 37, 38, 41, 42, 48, 54, 60, 69, 70, 71, 79, 82}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 186, 111, true⟩
  | 9 => ⟨0, 190, 111, true⟩
  | 13 => ⟨0, 186, 97, true⟩
  | 15 => ⟨0, 65, 79, true⟩
  | 16 => ⟨0, 48, 79, false⟩
  | 22 => ⟨0, 163, 60, false⟩
  | 24 => ⟨0, 199, 97, false⟩
  | 25 => ⟨0, 55, 128, true⟩
  | 28 => ⟨0, 55, 154, false⟩
  | 32 => ⟨0, 48, 95, true⟩
  | 33 => ⟨0, 190, 121, false⟩
  | 34 => ⟨0, 151, 82, false⟩
  | 37 => ⟨0, 186, 60, false⟩
  | 38 => ⟨0, 151, 116, false⟩
  | 41 => ⟨0, 43, 182, true⟩
  | 42 => ⟨0, 0, 182, false⟩
  | 48 => ⟨0, 0, 79, true⟩
  | 54 => ⟨0, 0, 128, false⟩
  | 60 => ⟨0, 163, 0, false⟩
  | 69 => ⟨0, 155, 154, true⟩
  | 70 => ⟨0, 84, 154, false⟩
  | 71 => ⟨0, 80, 82, true⟩
  | 79 => ⟨0, 0, 0, false⟩
  | 82 => ⟨0, 80, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 224 224 := by
  apply W101Side28.packRows labels 82 111 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 224) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_240700820833389a0d108

#print axioms W101.SevenPanelBoards.Board_240700820833389a0d108.tiles

namespace W101.SevenPanelBoards.Board_12ac010087210ac1c289
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {1, 4, 8, 10, 15, 16, 17, 23, 24, 26, 28, 33, 38, 41, 42, 43, 48, 57, 67, 68, 70, 72, 74, 77}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 148, 78, false⟩
  | 4 => ⟨0, 176, 114, false⟩
  | 8 => ⟨0, 150, 71, false⟩
  | 10 => ⟨0, 148, 79, false⟩
  | 15 => ⟨0, 57, 137, false⟩
  | 16 => ⟨0, 57, 120, true⟩
  | 17 => ⟨0, 159, 71, true⟩
  | 23 => ⟨0, 0, 97, false⟩
  | 24 => ⟨0, 0, 72, true⟩
  | 26 => ⟨0, 57, 152, false⟩
  | 28 => ⟨0, 148, 89, true⟩
  | 33 => ⟨0, 148, 118, true⟩
  | 38 => ⟨0, 181, 114, false⟩
  | 41 => ⟨0, 43, 178, true⟩
  | 42 => ⟨0, 0, 178, false⟩
  | 43 => ⟨0, 176, 71, false⟩
  | 48 => ⟨0, 24, 72, false⟩
  | 57 => ⟨0, 0, 120, true⟩
  | 67 => ⟨0, 153, 152, true⟩
  | 68 => ⟨0, 84, 152, false⟩
  | 70 => ⟨0, 150, 0, true⟩
  | 72 => ⟨0, 0, 0, false⟩
  | 74 => ⟨0, 73, 78, false⟩
  | 77 => ⟨0, 73, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 220 220 := by
  apply W101Side28.packRows labels 77 109 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 220) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_12ac010087210ac1c289

#print axioms W101.SevenPanelBoards.Board_12ac010087210ac1c289.tiles

namespace W101.SevenPanelBoards.Board_a01000160001c06303280c2
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 7, 8, 16, 18, 21, 22, 29, 30, 34, 35, 43, 44, 45, 62, 63, 65, 81, 90, 92}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 157, 196, true⟩
  | 7 => ⟨0, 168, 191, true⟩
  | 8 => ⟨0, 159, 191, false⟩
  | 16 => ⟨0, 159, 174, true⟩
  | 18 => ⟨0, 157, 199, true⟩
  | 21 => ⟨0, 136, 196, true⟩
  | 22 => ⟨0, 136, 174, false⟩
  | 29 => ⟨0, 97, 63, true⟩
  | 30 => ⟨0, 66, 63, false⟩
  | 34 => ⟨0, 102, 93, true⟩
  | 35 => ⟨0, 66, 93, false⟩
  | 43 => ⟨0, 175, 174, true⟩
  | 44 => ⟨0, 91, 174, false⟩
  | 45 => ⟨0, 91, 128, true⟩
  | 62 => ⟨0, 64, 0, true⟩
  | 63 => ⟨0, 0, 0, false⟩
  | 65 => ⟨0, 0, 63, false⟩
  | 81 => ⟨0, 136, 93, false⟩
  | 90 => ⟨0, 0, 128, false⟩
  | 92 => ⟨0, 126, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 218 218 := by
  apply W101Side28.packRows labels 92 108 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 218) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_a01000160001c06303280c2

#print axioms W101.SevenPanelBoards.Board_a01000160001c06303280c2.tiles
