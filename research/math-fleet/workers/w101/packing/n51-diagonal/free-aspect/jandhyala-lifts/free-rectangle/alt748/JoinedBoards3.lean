import W101Tables

/-! Square tilings from the coordinate archive fbe71daa473e3592b51baa5053a1ccfdb51f1d6d. -/

namespace W101.JoinedFrame.Board_1c2d18010c8a3
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {1, 2, 6, 8, 12, 15, 16, 21, 32, 33, 37, 39, 40, 42, 47, 48, 49}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 90, 90, false⟩
  | 2 => ⟨0, 96, 46, false⟩
  | 6 => ⟨0, 92, 48, false⟩
  | 8 => ⟨0, 99, 46, false⟩
  | 12 => ⟨0, 96, 33, true⟩
  | 15 => ⟨0, 0, 115, false⟩
  | 16 => ⟨0, 0, 98, true⟩
  | 21 => ⟨0, 108, 33, false⟩
  | 32 => ⟨0, 16, 98, false⟩
  | 33 => ⟨0, 96, 0, false⟩
  | 37 => ⟨0, 92, 54, false⟩
  | 39 => ⟨0, 90, 91, false⟩
  | 40 => ⟨0, 49, 90, false⟩
  | 42 => ⟨0, 49, 48, false⟩
  | 47 => ⟨0, 49, 0, true⟩
  | 48 => ⟨0, 0, 0, false⟩
  | 49 => ⟨0, 0, 48, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 130 130 := by
  apply W101Side28.packRows labels 49 64 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 130) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_1c2d18010c8a3

#print axioms W101.JoinedFrame.Board_1c2d18010c8a3.tiles

namespace W101.JoinedFrame.Board_1c2d18010c525
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {1, 3, 6, 9, 11, 15, 16, 21, 32, 33, 37, 39, 40, 42, 47, 48, 49}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 90, 90, false⟩
  | 3 => ⟨0, 96, 44, true⟩
  | 6 => ⟨0, 92, 48, false⟩
  | 9 => ⟨0, 99, 44, true⟩
  | 11 => ⟨0, 96, 33, false⟩
  | 15 => ⟨0, 0, 115, false⟩
  | 16 => ⟨0, 0, 98, true⟩
  | 21 => ⟨0, 108, 33, false⟩
  | 32 => ⟨0, 16, 98, false⟩
  | 33 => ⟨0, 96, 0, false⟩
  | 37 => ⟨0, 92, 54, false⟩
  | 39 => ⟨0, 90, 91, false⟩
  | 40 => ⟨0, 49, 90, false⟩
  | 42 => ⟨0, 49, 48, false⟩
  | 47 => ⟨0, 49, 0, true⟩
  | 48 => ⟨0, 0, 0, false⟩
  | 49 => ⟨0, 0, 48, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 130 130 := by
  apply W101Side28.packRows labels 49 64 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 130) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_1c2d18010c525

#print axioms W101.JoinedFrame.Board_1c2d18010c525.tiles

namespace W101.JoinedFrame.Board_c994a0021912c
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {3, 4, 6, 9, 13, 16, 17, 22, 34, 36, 39, 41, 44, 45, 48, 51, 52}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 101, 45, false⟩
  | 4 => ⟨0, 96, 93, false⟩
  | 6 => ⟨0, 98, 39, false⟩
  | 9 => ⟨0, 105, 39, false⟩
  | 13 => ⟨0, 101, 48, false⟩
  | 16 => ⟨0, 0, 122, false⟩
  | 17 => ⟨0, 0, 104, true⟩
  | 22 => ⟨0, 115, 39, false⟩
  | 34 => ⟨0, 17, 104, false⟩
  | 36 => ⟨0, 101, 61, false⟩
  | 39 => ⟨0, 98, 0, false⟩
  | 41 => ⟨0, 96, 97, false⟩
  | 44 => ⟨0, 52, 93, true⟩
  | 45 => ⟨0, 52, 0, false⟩
  | 48 => ⟨0, 52, 45, false⟩
  | 51 => ⟨0, 0, 0, false⟩
  | 52 => ⟨0, 0, 51, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 138 138 := by
  apply W101Side28.packRows labels 52 68 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 138) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c994a0021912c

#print axioms W101.JoinedFrame.Board_c994a0021912c.tiles

namespace W101.JoinedFrame.Board_68a91800431243
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {1, 2, 7, 10, 13, 17, 18, 23, 36, 37, 41, 44, 46, 48, 52, 54, 55}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 102, 100, false⟩
  | 2 => ⟨0, 108, 50, false⟩
  | 7 => ⟨0, 104, 52, true⟩
  | 10 => ⟨0, 111, 50, false⟩
  | 13 => ⟨0, 108, 37, false⟩
  | 17 => ⟨0, 0, 129, false⟩
  | 18 => ⟨0, 0, 110, true⟩
  | 23 => ⟨0, 122, 37, false⟩
  | 36 => ⟨0, 18, 110, false⟩
  | 37 => ⟨0, 108, 0, false⟩
  | 41 => ⟨0, 104, 60, false⟩
  | 44 => ⟨0, 102, 101, true⟩
  | 46 => ⟨0, 55, 100, false⟩
  | 48 => ⟨0, 55, 52, false⟩
  | 52 => ⟨0, 55, 0, false⟩
  | 54 => ⟨0, 0, 0, false⟩
  | 55 => ⟨0, 0, 54, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 146 146 := by
  apply W101Side28.packRows labels 55 72 row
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

end W101.JoinedFrame.Board_68a91800431243

#print axioms W101.JoinedFrame.Board_68a91800431243.tiles

namespace W101.JoinedFrame.Board_c1148228a4b80248
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {4, 7, 10, 20, 21, 22, 24, 27, 30, 32, 36, 38, 42, 48, 51, 53, 57, 63, 64}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 91, 91, false⟩
  | 7 => ⟨0, 132, 87, true⟩
  | 10 => ⟨0, 121, 48, false⟩
  | 20 => ⟨0, 0, 150, false⟩
  | 21 => ⟨0, 0, 128, true⟩
  | 22 => ⟨0, 116, 95, false⟩
  | 24 => ⟨0, 91, 95, false⟩
  | 27 => ⟨0, 64, 91, true⟩
  | 30 => ⟨0, 139, 87, false⟩
  | 32 => ⟨0, 64, 58, true⟩
  | 36 => ⟨0, 96, 58, true⟩
  | 38 => ⟨0, 132, 48, true⟩
  | 42 => ⟨0, 21, 128, false⟩
  | 48 => ⟨0, 121, 0, false⟩
  | 51 => ⟨0, 64, 119, false⟩
  | 53 => ⟨0, 116, 117, false⟩
  | 57 => ⟨0, 64, 0, true⟩
  | 63 => ⟨0, 0, 0, false⟩
  | 64 => ⟨0, 0, 63, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 170 170 := by
  apply W101Side28.packRows labels 64 84 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 170) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c1148228a4b80248

#print axioms W101.JoinedFrame.Board_c1148228a4b80248.tiles

namespace W101.JoinedFrame.Board_c1148228a8780244
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {3, 7, 10, 20, 21, 22, 23, 28, 30, 32, 36, 38, 42, 48, 51, 53, 57, 63, 64}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 93, 91, true⟩
  | 7 => ⟨0, 132, 87, true⟩
  | 10 => ⟨0, 121, 48, false⟩
  | 20 => ⟨0, 0, 150, false⟩
  | 21 => ⟨0, 0, 128, true⟩
  | 22 => ⟨0, 116, 95, false⟩
  | 23 => ⟨0, 93, 95, true⟩
  | 28 => ⟨0, 64, 91, false⟩
  | 30 => ⟨0, 139, 87, false⟩
  | 32 => ⟨0, 64, 58, true⟩
  | 36 => ⟨0, 96, 58, true⟩
  | 38 => ⟨0, 132, 48, true⟩
  | 42 => ⟨0, 21, 128, false⟩
  | 48 => ⟨0, 121, 0, false⟩
  | 51 => ⟨0, 64, 119, false⟩
  | 53 => ⟨0, 116, 117, false⟩
  | 57 => ⟨0, 64, 0, true⟩
  | 63 => ⟨0, 0, 0, false⟩
  | 64 => ⟨0, 0, 63, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 170 170 := by
  apply W101Side28.packRows labels 64 84 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 170) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c1148228a8780244

#print axioms W101.JoinedFrame.Board_c1148228a8780244.tiles
