import W101Tables

/-! Five explicit square dissections, with coordinates recovered in 50fe48c5477d8c7a5ff85b5395a451802a0d1456. -/

namespace W101.SevenPanelBoards.Board_2136cf40401c103419108
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {4, 9, 13, 16, 17, 23, 25, 26, 33, 39, 40, 41, 51, 59, 61, 62, 63, 64, 67, 68, 70, 71, 73, 74, 77, 82}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 234, 40, false⟩
  | 9 => ⟨0, 239, 34, true⟩
  | 13 => ⟨0, 234, 44, false⟩
  | 16 => ⟨0, 218, 40, true⟩
  | 17 => ⟨0, 200, 40, false⟩
  | 23 => ⟨0, 248, 34, false⟩
  | 25 => ⟨0, 0, 173, false⟩
  | 26 => ⟨0, 0, 146, true⟩
  | 33 => ⟨0, 239, 0, true⟩
  | 39 => ⟨0, 200, 0, true⟩
  | 40 => ⟨0, 231, 232, false⟩
  | 41 => ⟨0, 231, 190, true⟩
  | 51 => ⟨0, 26, 146, true⟩
  | 59 => ⟨0, 77, 68, true⟩
  | 61 => ⟨0, 211, 128, true⟩
  | 62 => ⟨0, 148, 128, false⟩
  | 63 => ⟨0, 136, 65, false⟩
  | 64 => ⟨0, 136, 0, true⟩
  | 67 => ⟨0, 69, 0, true⟩
  | 68 => ⟨0, 0, 0, false⟩
  | 70 => ⟨0, 77, 128, false⟩
  | 71 => ⟨0, 200, 57, false⟩
  | 73 => ⟨0, 75, 198, true⟩
  | 74 => ⟨0, 0, 198, false⟩
  | 77 => ⟨0, 0, 68, true⟩
  | 82 => ⟨0, 148, 190, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 272 272 := by
  apply W101Side28.packRows labels 82 135 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 272) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_2136cf40401c103419108

#print axioms W101.SevenPanelBoards.Board_2136cf40401c103419108.tiles

namespace W101.SevenPanelBoards.Board_213acf40401a083419108
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {4, 9, 13, 16, 17, 23, 25, 26, 32, 38, 40, 41, 51, 59, 61, 62, 63, 64, 67, 68, 70, 72, 73, 74, 77, 82}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 234, 38, false⟩
  | 9 => ⟨0, 239, 32, true⟩
  | 13 => ⟨0, 234, 42, false⟩
  | 16 => ⟨0, 218, 38, true⟩
  | 17 => ⟨0, 200, 38, false⟩
  | 23 => ⟨0, 248, 32, false⟩
  | 25 => ⟨0, 0, 173, false⟩
  | 26 => ⟨0, 0, 146, true⟩
  | 32 => ⟨0, 239, 0, false⟩
  | 38 => ⟨0, 200, 0, false⟩
  | 40 => ⟨0, 231, 232, false⟩
  | 41 => ⟨0, 231, 190, true⟩
  | 51 => ⟨0, 26, 146, true⟩
  | 59 => ⟨0, 77, 68, true⟩
  | 61 => ⟨0, 211, 128, true⟩
  | 62 => ⟨0, 148, 128, false⟩
  | 63 => ⟨0, 136, 65, false⟩
  | 64 => ⟨0, 136, 0, true⟩
  | 67 => ⟨0, 69, 0, true⟩
  | 68 => ⟨0, 0, 0, false⟩
  | 70 => ⟨0, 77, 128, false⟩
  | 72 => ⟨0, 200, 55, true⟩
  | 73 => ⟨0, 75, 198, true⟩
  | 74 => ⟨0, 0, 198, false⟩
  | 77 => ⟨0, 0, 68, true⟩
  | 82 => ⟨0, 148, 190, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 272 272 := by
  apply W101Side28.packRows labels 82 135 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 272) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_213acf40401a083419108

#print axioms W101.SevenPanelBoards.Board_213acf40401a083419108.tiles

namespace W101.SevenPanelBoards.Board_404010308010115a30b618380
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 9, 10, 16, 17, 22, 23, 25, 26, 28, 33, 34, 38, 40, 41, 43, 45, 49, 57, 68, 73, 74, 81, 91, 99}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 81, 239, true⟩
  | 9 => ⟨0, 71, 239, false⟩
  | 10 => ⟨0, 50, 194, true⟩
  | 16 => ⟨0, 44, 205, true⟩
  | 17 => ⟨0, 71, 222, false⟩
  | 22 => ⟨0, 180, 226, false⟩
  | 23 => ⟨0, 180, 202, true⟩
  | 25 => ⟨0, 122, 74, false⟩
  | 26 => ⟨0, 44, 222, false⟩
  | 28 => ⟨0, 60, 194, false⟩
  | 33 => ⟨0, 215, 168, true⟩
  | 34 => ⟨0, 180, 168, false⟩
  | 38 => ⟨0, 50, 156, false⟩
  | 40 => ⟨0, 81, 116, false⟩
  | 41 => ⟨0, 81, 74, true⟩
  | 43 => ⟨0, 0, 205, false⟩
  | 45 => ⟨0, 203, 202, true⟩
  | 49 => ⟨0, 0, 156, false⟩
  | 57 => ⟨0, 122, 99, false⟩
  | 68 => ⟨0, 180, 99, true⟩
  | 73 => ⟨0, 75, 0, true⟩
  | 74 => ⟨0, 0, 0, false⟩
  | 81 => ⟨0, 0, 74, true⟩
  | 91 => ⟨0, 89, 156, true⟩
  | 99 => ⟨0, 148, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 248 248 := by
  apply W101Side28.packRows labels 99 123 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 248) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_404010308010115a30b618380

#print axioms W101.SevenPanelBoards.Board_404010308010115a30b618380.tiles

namespace W101.SevenPanelBoards.Board_408010308010093a30b618380
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 9, 10, 16, 17, 22, 23, 25, 26, 28, 33, 34, 38, 40, 41, 42, 45, 48, 57, 68, 73, 74, 81, 92, 99}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 79, 239, true⟩
  | 9 => ⟨0, 69, 239, false⟩
  | 10 => ⟨0, 48, 194, true⟩
  | 16 => ⟨0, 42, 205, true⟩
  | 17 => ⟨0, 69, 222, false⟩
  | 22 => ⟨0, 180, 226, false⟩
  | 23 => ⟨0, 180, 202, true⟩
  | 25 => ⟨0, 122, 74, false⟩
  | 26 => ⟨0, 42, 222, false⟩
  | 28 => ⟨0, 58, 194, false⟩
  | 33 => ⟨0, 215, 168, true⟩
  | 34 => ⟨0, 180, 168, false⟩
  | 38 => ⟨0, 48, 156, false⟩
  | 40 => ⟨0, 81, 116, false⟩
  | 41 => ⟨0, 81, 74, true⟩
  | 42 => ⟨0, 0, 205, true⟩
  | 45 => ⟨0, 203, 202, true⟩
  | 48 => ⟨0, 0, 156, true⟩
  | 57 => ⟨0, 122, 99, false⟩
  | 68 => ⟨0, 180, 99, true⟩
  | 73 => ⟨0, 75, 0, true⟩
  | 74 => ⟨0, 0, 0, false⟩
  | 81 => ⟨0, 0, 74, true⟩
  | 92 => ⟨0, 87, 156, false⟩
  | 99 => ⟨0, 148, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 248 248 := by
  apply W101Side28.packRows labels 99 123 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 248) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_408010308010093a30b618380

#print axioms W101.SevenPanelBoards.Board_408010308010093a30b618380.tiles

namespace W101.SevenPanelBoards.Board_2dd0000020066087800000
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {24, 25, 26, 27, 32, 38, 39, 42, 43, 54, 77, 79, 80, 81, 83, 84, 86}

private def row : ℕ → Entry 0
  | 24 => ⟨0, 135, 106, false⟩
  | 25 => ⟨0, 135, 80, true⟩
  | 26 => ⟨0, 109, 135, true⟩
  | 27 => ⟨0, 81, 135, false⟩
  | 32 => ⟨0, 135, 130, false⟩
  | 38 => ⟨0, 208, 207, true⟩
  | 39 => ⟨0, 168, 207, false⟩
  | 42 => ⟨0, 204, 87, true⟩
  | 43 => ⟨0, 160, 87, false⟩
  | 54 => ⟨0, 81, 80, true⟩
  | 77 => ⟨0, 168, 130, false⟩
  | 79 => ⟨0, 81, 0, true⟩
  | 80 => ⟨0, 0, 0, false⟩
  | 81 => ⟨0, 0, 80, true⟩
  | 83 => ⟨0, 85, 162, true⟩
  | 84 => ⟨0, 0, 162, false⟩
  | 86 => ⟨0, 160, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 246 246 := by
  apply W101Side28.packRows labels 86 122 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 246) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_2dd0000020066087800000

#print axioms W101.SevenPanelBoards.Board_2dd0000020066087800000.tiles
