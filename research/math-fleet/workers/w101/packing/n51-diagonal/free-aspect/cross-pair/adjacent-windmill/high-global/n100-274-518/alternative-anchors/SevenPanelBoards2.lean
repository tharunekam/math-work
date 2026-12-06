import W101Tables

/-! Five explicit square dissections, with coordinates recovered in 50fe48c5477d8c7a5ff85b5395a451802a0d1456. -/

namespace W101.SevenPanelBoards.Board_630410000194e38661c380
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 9, 10, 15, 16, 17, 22, 23, 26, 27, 32, 33, 34, 38, 39, 40, 43, 45, 48, 49, 69, 75, 81, 82, 86, 87}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 82, 90, false⟩
  | 9 => ⟨0, 82, 80, true⟩
  | 10 => ⟨0, 126, 206, true⟩
  | 15 => ⟨0, 159, 191, false⟩
  | 16 => ⟨0, 159, 174, true⟩
  | 17 => ⟨0, 91, 80, true⟩
  | 22 => ⟨0, 40, 58, false⟩
  | 23 => ⟨0, 40, 34, true⟩
  | 26 => ⟨0, 110, 217, true⟩
  | 27 => ⟨0, 82, 217, false⟩
  | 32 => ⟨0, 126, 174, false⟩
  | 33 => ⟨0, 75, 0, true⟩
  | 34 => ⟨0, 40, 0, false⟩
  | 38 => ⟨0, 136, 206, false⟩
  | 39 => ⟨0, 0, 41, false⟩
  | 40 => ⟨0, 0, 0, true⟩
  | 43 => ⟨0, 82, 174, false⟩
  | 45 => ⟨0, 63, 34, true⟩
  | 48 => ⟨0, 108, 50, false⟩
  | 49 => ⟨0, 108, 0, true⟩
  | 69 => ⟨0, 175, 174, true⟩
  | 75 => ⟨0, 82, 98, true⟩
  | 81 => ⟨0, 0, 163, false⟩
  | 82 => ⟨0, 0, 80, true⟩
  | 86 => ⟨0, 157, 88, false⟩
  | 87 => ⟨0, 157, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 244 244 := by
  apply W101Side28.packRows labels 87 121 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 244) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_630410000194e38661c380

#print axioms W101.SevenPanelBoards.Board_630410000194e38661c380.tiles

namespace W101.SevenPanelBoards.Board_402103081010000243b300e80
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 10, 11, 12, 21, 22, 25, 26, 28, 29, 30, 35, 38, 57, 65, 72, 77, 78, 85, 90, 99}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 39, 30, false⟩
  | 10 => ⟨0, 59, 63, false⟩
  | 11 => ⟨0, 59, 51, true⟩
  | 12 => ⟨0, 36, 38, true⟩
  | 21 => ⟨0, 48, 30, false⟩
  | 22 => ⟨0, 36, 51, false⟩
  | 25 => ⟨0, 117, 73, true⟩
  | 26 => ⟨0, 90, 73, false⟩
  | 28 => ⟨0, 213, 214, false⟩
  | 29 => ⟨0, 213, 184, true⟩
  | 30 => ⟨0, 39, 0, false⟩
  | 35 => ⟨0, 0, 38, false⟩
  | 38 => ⟨0, 0, 0, false⟩
  | 57 => ⟨0, 156, 184, true⟩
  | 65 => ⟨0, 90, 99, false⟩
  | 72 => ⟨0, 70, 0, true⟩
  | 77 => ⟨0, 79, 164, true⟩
  | 78 => ⟨0, 0, 164, false⟩
  | 85 => ⟨0, 156, 99, false⟩
  | 90 => ⟨0, 0, 73, true⟩
  | 99 => ⟨0, 142, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 242 242 := by
  apply W101Side28.packRows labels 99 120 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 242) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_402103081010000243b300e80

#print axioms W101.SevenPanelBoards.Board_402103081010000243b300e80.tiles

namespace W101.SevenPanelBoards.Board_200010c2300093988bc0c208
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {4, 10, 15, 16, 23, 24, 25, 26, 28, 32, 36, 37, 40, 41, 42, 45, 48, 61, 62, 66, 71, 72, 77, 94}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 45, 197, true⟩
  | 10 => ⟨0, 197, 38, false⟩
  | 15 => ⟨0, 33, 219, false⟩
  | 16 => ⟨0, 33, 202, true⟩
  | 23 => ⟨0, 173, 25, false⟩
  | 24 => ⟨0, 173, 0, true⟩
  | 25 => ⟨0, 208, 65, false⟩
  | 26 => ⟨0, 208, 38, true⟩
  | 28 => ⟨0, 95, 62, false⟩
  | 32 => ⟨0, 0, 202, false⟩
  | 36 => ⟨0, 49, 197, true⟩
  | 37 => ⟨0, 197, 0, true⟩
  | 40 => ⟨0, 45, 156, true⟩
  | 41 => ⟨0, 167, 48, true⟩
  | 42 => ⟨0, 124, 48, false⟩
  | 45 => ⟨0, 0, 156, true⟩
  | 48 => ⟨0, 124, 0, false⟩
  | 61 => ⟨0, 63, 0, true⟩
  | 62 => ⟨0, 0, 0, false⟩
  | 66 => ⟨0, 95, 90, false⟩
  | 71 => ⟨0, 162, 163, false⟩
  | 72 => ⟨0, 162, 90, true⟩
  | 77 => ⟨0, 85, 156, true⟩
  | 94 => ⟨0, 0, 62, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 234 234 := by
  apply W101Side28.packRows labels 94 116 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 234) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_200010c2300093988bc0c208

#print axioms W101.SevenPanelBoards.Board_200010c2300093988bc0c208.tiles

namespace W101.SevenPanelBoards.Board_8c00c0c6020000c1810430
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {5, 6, 11, 17, 24, 25, 31, 32, 50, 58, 59, 63, 64, 71, 72, 83, 84, 88}

private def row : ℕ → Entry 0
  | 5 => ⟨0, 72, 113, false⟩
  | 6 => ⟨0, 72, 106, true⟩
  | 11 => ⟨0, 78, 106, true⟩
  | 17 => ⟨0, 72, 88, true⟩
  | 24 => ⟨0, 72, 144, false⟩
  | 25 => ⟨0, 72, 118, true⟩
  | 31 => ⟨0, 200, 201, false⟩
  | 32 => ⟨0, 200, 168, true⟩
  | 50 => ⟨0, 97, 118, false⟩
  | 58 => ⟨0, 89, 60, false⟩
  | 59 => ⟨0, 89, 0, true⟩
  | 63 => ⟨0, 137, 168, true⟩
  | 64 => ⟨0, 72, 168, false⟩
  | 71 => ⟨0, 0, 161, false⟩
  | 72 => ⟨0, 0, 88, true⟩
  | 83 => ⟨0, 148, 85, false⟩
  | 84 => ⟨0, 148, 0, true⟩
  | 88 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 232 232 := by
  apply W101Side28.packRows labels 88 115 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 232) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_8c00c0c6020000c1810430

#print axioms W101.SevenPanelBoards.Board_8c00c0c6020000c1810430.tiles

namespace W101.SevenPanelBoards.Board_82203182020000006405381
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {1, 8, 9, 10, 13, 15, 23, 26, 27, 54, 62, 68, 69, 73, 74, 82, 86, 92}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 102, 83, false⟩
  | 8 => ⟨0, 96, 84, true⟩
  | 9 => ⟨0, 86, 84, false⟩
  | 10 => ⟨0, 104, 83, false⟩
  | 13 => ⟨0, 102, 69, true⟩
  | 15 => ⟨0, 86, 69, false⟩
  | 23 => ⟨0, 115, 69, true⟩
  | 26 => ⟨0, 203, 204, false⟩
  | 27 => ⟨0, 203, 176, true⟩
  | 54 => ⟨0, 148, 176, false⟩
  | 62 => ⟨0, 86, 93, true⟩
  | 68 => ⟨0, 70, 0, true⟩
  | 69 => ⟨0, 0, 0, false⟩
  | 73 => ⟨0, 75, 156, true⟩
  | 74 => ⟨0, 0, 156, false⟩
  | 82 => ⟨0, 148, 93, true⟩
  | 86 => ⟨0, 0, 69, true⟩
  | 92 => ⟨0, 138, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 230 230 := by
  apply W101Side28.packRows labels 92 114 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 230) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_82203182020000006405381

#print axioms W101.SevenPanelBoards.Board_82203182020000006405381.tiles
