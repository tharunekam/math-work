import W101Tables

/-! Five explicit square dissections, with coordinates recovered in 50fe48c5477d8c7a5ff85b5395a451802a0d1456. -/

namespace W101.SevenPanelBoards.Board_80800000801061b00418000
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {16, 17, 23, 33, 34, 36, 37, 42, 43, 49, 60, 84, 92}

private def row : ℕ → Entry 0
  | 16 => ⟨0, 162, 0, true⟩
  | 17 => ⟨0, 144, 0, false⟩
  | 23 => ⟨0, 37, 61, true⟩
  | 33 => ⟨0, 144, 52, false⟩
  | 34 => ⟨0, 144, 17, true⟩
  | 36 => ⟨0, 0, 99, false⟩
  | 37 => ⟨0, 0, 61, true⟩
  | 42 => ⟨0, 44, 135, true⟩
  | 43 => ⟨0, 0, 135, false⟩
  | 49 => ⟨0, 37, 85, true⟩
  | 60 => ⟨0, 0, 0, true⟩
  | 84 => ⟨0, 60, 0, true⟩
  | 92 => ⟨0, 86, 85, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 178 178 := by
  apply W101Side28.packRows labels 92 88 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 178) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_80800000801061b00418000

#print axioms W101.SevenPanelBoards.Board_80800000801061b00418000.tiles

namespace W101.SevenPanelBoards.Board_201002010181c03036200
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {10, 14, 15, 17, 18, 25, 26, 35, 36, 37, 44, 45, 53, 62, 73, 82}

private def row : ℕ → Entry 0
  | 10 => ⟨0, 52, 63, true⟩
  | 14 => ⟨0, 68, 74, true⟩
  | 15 => ⟨0, 52, 74, false⟩
  | 17 => ⟨0, 155, 119, true⟩
  | 18 => ⟨0, 136, 119, false⟩
  | 25 => ⟨0, 27, 63, true⟩
  | 26 => ⟨0, 0, 63, false⟩
  | 35 => ⟨0, 136, 137, false⟩
  | 36 => ⟨0, 135, 38, false⟩
  | 37 => ⟨0, 135, 0, true⟩
  | 44 => ⟨0, 128, 74, true⟩
  | 45 => ⟨0, 82, 74, false⟩
  | 53 => ⟨0, 82, 119, false⟩
  | 62 => ⟨0, 0, 0, true⟩
  | 73 => ⟨0, 62, 0, true⟩
  | 82 => ⟨0, 0, 89, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 172 172 := by
  apply W101Side28.packRows labels 82 85 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 172) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_201002010181c03036200

#print axioms W101.SevenPanelBoards.Board_201002010181c03036200.tiles

namespace W101.SevenPanelBoards.Board_1000000180020028009011180
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 9, 13, 17, 25, 28, 40, 42, 54, 68, 69, 97}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 158, 42, true⟩
  | 9 => ⟨0, 148, 42, false⟩
  | 13 => ⟨0, 40, 55, false⟩
  | 17 => ⟨0, 148, 51, false⟩
  | 25 => ⟨0, 123, 42, true⟩
  | 28 => ⟨0, 40, 68, false⟩
  | 40 => ⟨0, 0, 55, true⟩
  | 42 => ⟨0, 123, 0, false⟩
  | 54 => ⟨0, 0, 0, true⟩
  | 68 => ⟨0, 54, 0, false⟩
  | 69 => ⟨0, 0, 96, true⟩
  | 97 => ⟨0, 69, 68, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 166 166 := by
  apply W101Side28.packRows labels 97 82 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 166) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_1000000180020028009011180

#print axioms W101.SevenPanelBoards.Board_1000000180020028009011180.tiles

namespace W101.SevenPanelBoards.Board_8600180db0081d381
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {1, 8, 9, 10, 13, 15, 16, 17, 24, 33, 34, 36, 37, 39, 40, 48, 49, 62, 63, 68}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 79, 88, false⟩
  | 8 => ⟨0, 73, 89, true⟩
  | 9 => ⟨0, 63, 89, false⟩
  | 10 => ⟨0, 81, 88, false⟩
  | 13 => ⟨0, 79, 74, true⟩
  | 15 => ⟨0, 63, 74, false⟩
  | 16 => ⟨0, 63, 58, false⟩
  | 17 => ⟨0, 63, 40, true⟩
  | 24 => ⟨0, 92, 74, false⟩
  | 33 => ⟨0, 132, 133, false⟩
  | 34 => ⟨0, 132, 98, true⟩
  | 36 => ⟨0, 80, 38, false⟩
  | 37 => ⟨0, 80, 0, true⟩
  | 39 => ⟨0, 41, 0, true⟩
  | 40 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 117, 50, false⟩
  | 49 => ⟨0, 117, 0, true⟩
  | 62 => ⟨0, 0, 104, false⟩
  | 63 => ⟨0, 0, 40, true⟩
  | 68 => ⟨0, 63, 98, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 166 166 := by
  apply W101Side28.packRows labels 68 82 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 166) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_8600180db0081d381

#print axioms W101.SevenPanelBoards.Board_8600180db0081d381.tiles

namespace W101.SevenPanelBoards.Board_40000018004000900210e600
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {10, 11, 14, 15, 16, 21, 26, 37, 40, 55, 68, 69, 95}

private def row : ℕ → Entry 0
  | 10 => ⟨0, 154, 37, true⟩
  | 11 => ⟨0, 142, 37, false⟩
  | 14 => ⟨0, 41, 55, false⟩
  | 15 => ⟨0, 126, 54, false⟩
  | 16 => ⟨0, 126, 37, true⟩
  | 21 => ⟨0, 142, 48, false⟩
  | 26 => ⟨0, 41, 69, false⟩
  | 37 => ⟨0, 126, 0, false⟩
  | 40 => ⟨0, 0, 55, false⟩
  | 55 => ⟨0, 0, 0, false⟩
  | 68 => ⟨0, 0, 95, true⟩
  | 69 => ⟨0, 56, 0, false⟩
  | 95 => ⟨0, 68, 69, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 164 164 := by
  apply W101Side28.packRows labels 95 81 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 164) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_40000018004000900210e600

#print axioms W101.SevenPanelBoards.Board_40000018004000900210e600.tiles
