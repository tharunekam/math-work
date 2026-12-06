import W101Tables

/-! Five explicit square dissections, with coordinates recovered in 50fe48c5477d8c7a5ff85b5395a451802a0d1456. -/

namespace W101.SevenPanelBoards.Board_4000000c0020028009011180
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 9, 13, 17, 25, 28, 40, 42, 54, 67, 68, 95}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 156, 42, true⟩
  | 9 => ⟨0, 146, 42, false⟩
  | 13 => ⟨0, 40, 55, false⟩
  | 17 => ⟨0, 146, 51, false⟩
  | 25 => ⟨0, 121, 42, true⟩
  | 28 => ⟨0, 40, 68, false⟩
  | 40 => ⟨0, 0, 55, true⟩
  | 42 => ⟨0, 121, 0, false⟩
  | 54 => ⟨0, 0, 0, true⟩
  | 67 => ⟨0, 54, 0, true⟩
  | 68 => ⟨0, 0, 96, false⟩
  | 95 => ⟨0, 69, 68, true⟩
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

end W101.SevenPanelBoards.Board_4000000c0020028009011180

#print axioms W101.SevenPanelBoards.Board_4000000c0020028009011180.tiles

namespace W101.SevenPanelBoards.Board_80c400003333200e00
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {10, 11, 12, 22, 25, 26, 29, 30, 33, 34, 37, 38, 59, 63, 64, 72}

private def row : ℕ → Entry 0
  | 10 => ⟨0, 128, 152, false⟩
  | 11 => ⟨0, 128, 140, true⟩
  | 12 => ⟨0, 76, 60, false⟩
  | 22 => ⟨0, 139, 140, false⟩
  | 25 => ⟨0, 103, 72, true⟩
  | 26 => ⟨0, 76, 72, false⟩
  | 29 => ⟨0, 59, 31, false⟩
  | 30 => ⟨0, 59, 0, true⟩
  | 33 => ⟨0, 128, 107, false⟩
  | 34 => ⟨0, 128, 72, true⟩
  | 37 => ⟨0, 39, 60, true⟩
  | 38 => ⟨0, 0, 60, false⟩
  | 59 => ⟨0, 0, 0, true⟩
  | 63 => ⟨0, 65, 98, true⟩
  | 64 => ⟨0, 0, 98, false⟩
  | 72 => ⟨0, 89, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 162 162 := by
  apply W101Side28.packRows labels 72 80 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 162) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_80c400003333200e00

#print axioms W101.SevenPanelBoards.Board_80c400003333200e00.tiles

namespace W101.SevenPanelBoards.Board_24000000091928201c180
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 9, 15, 16, 17, 26, 32, 34, 37, 40, 41, 45, 48, 79, 82}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 37, 95, true⟩
  | 9 => ⟨0, 27, 95, false⟩
  | 15 => ⟨0, 65, 0, true⟩
  | 16 => ⟨0, 48, 0, false⟩
  | 17 => ⟨0, 27, 104, false⟩
  | 26 => ⟨0, 0, 95, false⟩
  | 32 => ⟨0, 48, 16, true⟩
  | 34 => ⟨0, 45, 49, false⟩
  | 37 => ⟨0, 45, 83, true⟩
  | 40 => ⟨0, 42, 121, true⟩
  | 41 => ⟨0, 0, 121, false⟩
  | 45 => ⟨0, 0, 49, true⟩
  | 48 => ⟨0, 0, 0, true⟩
  | 79 => ⟨0, 82, 83, false⟩
  | 82 => ⟨0, 80, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 162 162 := by
  apply W101Side28.packRows labels 82 80 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 162) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_24000000091928201c180

#print axioms W101.SevenPanelBoards.Board_24000000091928201c180.tiles

namespace W101.SevenPanelBoards.Board_80080020a3091806600
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {10, 11, 14, 15, 24, 25, 29, 32, 37, 38, 42, 44, 50, 64, 76}

private def row : ℕ → Entry 0
  | 10 => ⟨0, 54, 65, true⟩
  | 11 => ⟨0, 42, 65, false⟩
  | 14 => ⟨0, 61, 108, true⟩
  | 15 => ⟨0, 45, 108, false⟩
  | 24 => ⟨0, 128, 0, true⟩
  | 25 => ⟨0, 102, 0, false⟩
  | 29 => ⟨0, 45, 123, false⟩
  | 32 => ⟨0, 42, 76, false⟩
  | 37 => ⟨0, 64, 39, false⟩
  | 38 => ⟨0, 64, 0, true⟩
  | 42 => ⟨0, 0, 65, true⟩
  | 44 => ⟨0, 0, 108, false⟩
  | 50 => ⟨0, 102, 25, true⟩
  | 64 => ⟨0, 0, 0, true⟩
  | 76 => ⟨0, 75, 76, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 152 152 := by
  apply W101Side28.packRows labels 76 75 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 152) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_80080020a3091806600

#print axioms W101.SevenPanelBoards.Board_80080020a3091806600.tiles

namespace W101.SevenPanelBoards.Board_100004000103a1a0280d2
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 5, 7, 8, 16, 18, 26, 28, 29, 34, 36, 37, 38, 45, 63, 81}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 109, 120, false⟩
  | 5 => ⟨0, 112, 116, true⟩
  | 7 => ⟨0, 109, 122, false⟩
  | 8 => ⟨0, 101, 120, true⟩
  | 16 => ⟨0, 101, 129, true⟩
  | 18 => ⟨0, 45, 63, false⟩
  | 26 => ⟨0, 74, 120, false⟩
  | 28 => ⟨0, 45, 81, false⟩
  | 29 => ⟨0, 117, 116, true⟩
  | 34 => ⟨0, 112, 81, true⟩
  | 36 => ⟨0, 38, 109, true⟩
  | 37 => ⟨0, 0, 109, false⟩
  | 38 => ⟨0, 74, 81, true⟩
  | 45 => ⟨0, 0, 63, true⟩
  | 63 => ⟨0, 0, 0, false⟩
  | 81 => ⟨0, 64, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 146 146 := by
  apply W101Side28.packRows labels 81 72 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 146) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.SevenPanelBoards.Board_100004000103a1a0280d2

#print axioms W101.SevenPanelBoards.Board_100004000103a1a0280d2.tiles
