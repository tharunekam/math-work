import W101Tables

/-! Five explicit square dissections, with coordinates recovered in 50fe48c5477d8c7a5ff85b5395a451802a0d1456. -/

namespace W101.SevenPanelBoards.Board_378200010130be19201
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {1, 10, 13, 16, 17, 22, 23, 24, 25, 26, 28, 33, 34, 37, 45, 62, 68, 69, 70, 71, 73, 74}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 70, 72, true⟩
  | 10 => ⟨0, 122, 173, false⟩
  | 13 => ⟨0, 108, 173, false⟩
  | 16 => ⟨0, 133, 167, false⟩
  | 17 => ⟨0, 133, 149, true⟩
  | 22 => ⟨0, 144, 127, false⟩
  | 23 => ⟨0, 144, 103, true⟩
  | 24 => ⟨0, 108, 149, false⟩
  | 25 => ⟨0, 97, 186, true⟩
  | 26 => ⟨0, 70, 186, false⟩
  | 28 => ⟨0, 122, 183, true⟩
  | 33 => ⟨0, 179, 69, true⟩
  | 34 => ⟨0, 144, 69, false⟩
  | 37 => ⟨0, 70, 149, false⟩
  | 45 => ⟨0, 167, 103, true⟩
  | 62 => ⟨0, 150, 149, true⟩
  | 68 => ⟨0, 144, 0, true⟩
  | 69 => ⟨0, 0, 143, false⟩
  | 70 => ⟨0, 0, 72, true⟩
  | 71 => ⟨0, 0, 0, true⟩
  | 73 => ⟨0, 71, 0, true⟩
  | 74 => ⟨0, 70, 74, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 212 212 := by
  apply W101Side28.packRows labels 74 105 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 212) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_378200010130be19201

#print axioms W101.SevenPanelBoards.Board_378200010130be19201.tiles

namespace W101.SevenPanelBoards.Board_4010082340006cc110c600
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {10, 11, 15, 16, 21, 25, 31, 32, 35, 36, 38, 39, 55, 57, 58, 62, 68, 77, 87}

private def row : ℕ → Entry 0
  | 10 => ⟨0, 194, 56, true⟩
  | 11 => ⟨0, 182, 56, false⟩
  | 15 => ⟨0, 53, 88, true⟩
  | 16 => ⟨0, 36, 88, false⟩
  | 21 => ⟨0, 182, 67, false⟩
  | 25 => ⟨0, 36, 63, false⟩
  | 31 => ⟨0, 36, 104, false⟩
  | 32 => ⟨0, 149, 56, false⟩
  | 35 => ⟨0, 0, 100, false⟩
  | 36 => ⟨0, 0, 63, true⟩
  | 38 => ⟨0, 166, 165, true⟩
  | 39 => ⟨0, 126, 165, false⟩
  | 55 => ⟨0, 149, 0, true⟩
  | 57 => ⟨0, 68, 147, false⟩
  | 58 => ⟨0, 68, 88, true⟩
  | 62 => ⟨0, 0, 0, true⟩
  | 68 => ⟨0, 0, 135, true⟩
  | 77 => ⟨0, 126, 88, false⟩
  | 87 => ⟨0, 62, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 204 204 := by
  apply W101Side28.packRows labels 87 101 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 204) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_4010082340006cc110c600

#print axioms W101.SevenPanelBoards.Board_4010082340006cc110c600.tiles

namespace W101.SevenPanelBoards.Board_800218c0010c40003282c2
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 7, 8, 10, 16, 18, 21, 22, 39, 43, 44, 49, 63, 64, 68, 69, 74, 88}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 96, 22, true⟩
  | 7 => ⟨0, 107, 17, true⟩
  | 8 => ⟨0, 98, 17, false⟩
  | 10 => ⟨0, 64, 74, false⟩
  | 16 => ⟨0, 98, 0, true⟩
  | 18 => ⟨0, 96, 25, true⟩
  | 21 => ⟨0, 75, 22, true⟩
  | 22 => ⟨0, 75, 0, false⟩
  | 39 => ⟨0, 75, 44, true⟩
  | 43 => ⟨0, 159, 89, true⟩
  | 44 => ⟨0, 114, 89, false⟩
  | 49 => ⟨0, 64, 84, false⟩
  | 63 => ⟨0, 0, 139, false⟩
  | 64 => ⟨0, 0, 74, true⟩
  | 68 => ⟨0, 134, 133, true⟩
  | 69 => ⟨0, 64, 133, false⟩
  | 74 => ⟨0, 0, 0, false⟩
  | 88 => ⟨0, 114, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 202 202 := by
  apply W101Side28.packRows labels 88 100 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 202) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_800218c0010c40003282c2

#print axioms W101.SevenPanelBoards.Board_800218c0010c40003282c2.tiles

namespace W101.SevenPanelBoards.Board_308200000e6c20300c00
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {11, 12, 21, 22, 30, 35, 36, 38, 39, 42, 43, 44, 66, 72, 77, 78}

private def row : ℕ → Entry 0
  | 11 => ⟨0, 99, 67, true⟩
  | 12 => ⟨0, 86, 67, false⟩
  | 21 => ⟨0, 89, 45, true⟩
  | 22 => ⟨0, 66, 45, false⟩
  | 30 => ⟨0, 86, 79, true⟩
  | 35 => ⟨0, 153, 152, true⟩
  | 36 => ⟨0, 116, 152, false⟩
  | 38 => ⟨0, 77, 150, false⟩
  | 39 => ⟨0, 77, 110, true⟩
  | 42 => ⟨0, 44, 67, true⟩
  | 43 => ⟨0, 0, 67, false⟩
  | 44 => ⟨0, 66, 0, true⟩
  | 66 => ⟨0, 0, 0, true⟩
  | 72 => ⟨0, 116, 79, true⟩
  | 77 => ⟨0, 0, 110, true⟩
  | 78 => ⟨0, 110, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 188 188 := by
  apply W101Side28.packRows labels 78 93 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 188) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_308200000e6c20300c00

#print axioms W101.SevenPanelBoards.Board_308200000e6c20300c00.tiles

namespace W101.SevenPanelBoards.Board_4db20040007014180
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 9, 15, 17, 25, 26, 27, 43, 54, 57, 58, 60, 61, 63, 64, 67}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 44, 35, false⟩
  | 9 => ⟨0, 44, 25, true⟩
  | 15 => ⟨0, 54, 43, false⟩
  | 17 => ⟨0, 53, 25, true⟩
  | 25 => ⟨0, 44, 0, false⟩
  | 26 => ⟨0, 28, 98, true⟩
  | 27 => ⟨0, 0, 98, false⟩
  | 43 => ⟨0, 0, 0, false⟩
  | 54 => ⟨0, 0, 43, true⟩
  | 57 => ⟨0, 129, 0, true⟩
  | 58 => ⟨0, 70, 0, false⟩
  | 60 => ⟨0, 62, 125, true⟩
  | 61 => ⟨0, 0, 125, false⟩
  | 63 => ⟨0, 122, 123, false⟩
  | 64 => ⟨0, 122, 58, true⟩
  | 67 => ⟨0, 54, 58, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 186 186 := by
  apply W101Side28.packRows labels 67 92 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 186) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_4db20040007014180

#print axioms W101.SevenPanelBoards.Board_4db20040007014180.tiles
