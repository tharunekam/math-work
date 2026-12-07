import W101Tables

/-! Square tilings from the coordinate archive fbe71daa473e3592b51baa5053a1ccfdb51f1d6d. -/

namespace W101.JoinedFrame.Board_1d00015800a22e34008
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {4, 15, 17, 18, 22, 23, 24, 26, 30, 34, 36, 48, 49, 51, 53, 69, 71, 72, 73}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 164, 158, true⟩
  | 15 => ⟨0, 145, 70, true⟩
  | 17 => ⟨0, 127, 141, false⟩
  | 18 => ⟨0, 142, 51, true⟩
  | 22 => ⟨0, 145, 136, false⟩
  | 23 => ⟨0, 0, 171, false⟩
  | 24 => ⟨0, 0, 146, true⟩
  | 26 => ⟨0, 168, 136, true⟩
  | 30 => ⟨0, 164, 163, true⟩
  | 34 => ⟨0, 160, 51, true⟩
  | 36 => ⟨0, 127, 158, false⟩
  | 48 => ⟨0, 24, 146, false⟩
  | 49 => ⟨0, 145, 86, true⟩
  | 51 => ⟨0, 142, 0, false⟩
  | 53 => ⟨0, 73, 141, false⟩
  | 69 => ⟨0, 73, 0, true⟩
  | 71 => ⟨0, 73, 70, false⟩
  | 72 => ⟨0, 0, 0, false⟩
  | 73 => ⟨0, 0, 72, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 194 194 := by
  apply W101Side28.packRows labels 73 96 row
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

end W101.JoinedFrame.Board_1d00015800a22e34008

#print axioms W101.JoinedFrame.Board_1d00015800a22e34008.tiles

namespace W101.JoinedFrame.Board_1b4b4043302
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 9, 10, 13, 14, 19, 27, 29, 30, 32, 35, 37, 38, 40, 41}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 77, 75, true⟩
  | 9 => ⟨0, 80, 29, false⟩
  | 10 => ⟨0, 79, 38, false⟩
  | 13 => ⟨0, 0, 97, false⟩
  | 14 => ⟨0, 0, 82, true⟩
  | 19 => ⟨0, 90, 29, false⟩
  | 27 => ⟨0, 14, 82, true⟩
  | 29 => ⟨0, 80, 0, false⟩
  | 30 => ⟨0, 79, 48, false⟩
  | 32 => ⟨0, 77, 78, false⟩
  | 35 => ⟨0, 41, 75, false⟩
  | 37 => ⟨0, 41, 38, false⟩
  | 38 => ⟨0, 41, 0, false⟩
  | 40 => ⟨0, 0, 0, false⟩
  | 41 => ⟨0, 0, 40, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 110 110 := by
  apply W101Side28.packRows labels 41 54 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 110) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_1b4b4043302

#print axioms W101.JoinedFrame.Board_1b4b4043302.tiles

namespace W101.JoinedFrame.Board_c95132de02a
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 4, 6, 14, 15, 16, 17, 19, 20, 22, 25, 26, 29, 33, 35, 37, 40, 43, 44}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 63, 63, false⟩
  | 4 => ⟨0, 92, 61, false⟩
  | 6 => ⟨0, 85, 34, false⟩
  | 14 => ⟨0, 0, 104, false⟩
  | 15 => ⟨0, 0, 88, true⟩
  | 16 => ⟨0, 80, 65, false⟩
  | 17 => ⟨0, 63, 65, true⟩
  | 19 => ⟨0, 44, 63, true⟩
  | 20 => ⟨0, 97, 61, false⟩
  | 22 => ⟨0, 44, 40, true⟩
  | 25 => ⟨0, 66, 40, false⟩
  | 26 => ⟨0, 92, 34, true⟩
  | 29 => ⟨0, 15, 88, true⟩
  | 33 => ⟨0, 85, 0, true⟩
  | 35 => ⟨0, 44, 83, false⟩
  | 37 => ⟨0, 80, 81, false⟩
  | 40 => ⟨0, 44, 0, false⟩
  | 43 => ⟨0, 0, 0, false⟩
  | 44 => ⟨0, 0, 43, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 118 118 := by
  apply W101Side28.packRows labels 44 58 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 118) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c95132de02a

#print axioms W101.JoinedFrame.Board_c95132de02a.tiles

namespace W101.JoinedFrame.Board_60000088446320988
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {4, 8, 9, 12, 18, 21, 22, 26, 27, 31, 35, 40, 44, 66, 67}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 35, 98, true⟩
  | 8 => ⟨0, 39, 85, false⟩
  | 9 => ⟨0, 39, 93, true⟩
  | 12 => ⟨0, 27, 85, true⟩
  | 18 => ⟨0, 48, 85, false⟩
  | 21 => ⟨0, 0, 0, false⟩
  | 22 => ⟨0, 0, 21, true⟩
  | 26 => ⟨0, 0, 44, false⟩
  | 27 => ⟨0, 0, 70, true⟩
  | 31 => ⟨0, 35, 103, false⟩
  | 35 => ⟨0, 0, 98, true⟩
  | 40 => ⟨0, 27, 44, true⟩
  | 44 => ⟨0, 22, 0, false⟩
  | 66 => ⟨0, 67, 68, false⟩
  | 67 => ⟨0, 67, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 134 134 := by
  apply W101Side28.packRows labels 67 66 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 134) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_60000088446320988

#print axioms W101.JoinedFrame.Board_60000088446320988.tiles

namespace W101.JoinedFrame.Board_c0000108486621188
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {4, 8, 9, 13, 18, 22, 23, 26, 27, 32, 35, 40, 45, 67, 68}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 35, 100, false⟩
  | 8 => ⟨0, 40, 86, false⟩
  | 9 => ⟨0, 40, 94, true⟩
  | 13 => ⟨0, 27, 86, true⟩
  | 18 => ⟨0, 49, 86, false⟩
  | 22 => ⟨0, 0, 0, false⟩
  | 23 => ⟨0, 0, 22, true⟩
  | 26 => ⟨0, 0, 46, false⟩
  | 27 => ⟨0, 0, 72, true⟩
  | 32 => ⟨0, 35, 104, false⟩
  | 35 => ⟨0, 0, 100, true⟩
  | 40 => ⟨0, 27, 46, false⟩
  | 45 => ⟨0, 23, 0, true⟩
  | 67 => ⟨0, 68, 69, false⟩
  | 68 => ⟨0, 68, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 136 136 := by
  apply W101Side28.packRows labels 68 67 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 136) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c0000108486621188

#print axioms W101.JoinedFrame.Board_c0000108486621188.tiles

namespace W101.JoinedFrame.Board_c0000108846612188
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {4, 8, 9, 14, 17, 22, 23, 26, 27, 31, 36, 40, 45, 67, 68}

private def row : ℕ → Entry 0
  | 4 => ⟨0, 37, 100, false⟩
  | 8 => ⟨0, 42, 86, false⟩
  | 9 => ⟨0, 42, 94, true⟩
  | 14 => ⟨0, 27, 86, false⟩
  | 17 => ⟨0, 51, 86, true⟩
  | 22 => ⟨0, 0, 0, false⟩
  | 23 => ⟨0, 0, 22, true⟩
  | 26 => ⟨0, 0, 46, false⟩
  | 27 => ⟨0, 0, 72, true⟩
  | 31 => ⟨0, 37, 104, true⟩
  | 36 => ⟨0, 0, 100, false⟩
  | 40 => ⟨0, 27, 46, false⟩
  | 45 => ⟨0, 23, 0, true⟩
  | 67 => ⟨0, 68, 69, false⟩
  | 68 => ⟨0, 68, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 136 136 := by
  apply W101Side28.packRows labels 68 67 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 136) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c0000108846612188

#print axioms W101.JoinedFrame.Board_c0000108846612188.tiles
