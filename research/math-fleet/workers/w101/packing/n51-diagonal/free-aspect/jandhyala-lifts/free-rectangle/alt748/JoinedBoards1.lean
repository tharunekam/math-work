import W101Tables

/-! Square tilings from the coordinate archive fbe71daa473e3592b51baa5053a1ccfdb51f1d6d. -/

namespace W101.JoinedFrame.Board_c480448d741141
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {1, 7, 9, 13, 19, 21, 22, 23, 25, 27, 28, 32, 35, 39, 48, 51, 55, 56}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 115, 118, false⟩
  | 7 => ⟨0, 108, 92, true⟩
  | 9 => ⟨0, 108, 49, true⟩
  | 13 => ⟨0, 104, 35, true⟩
  | 19 => ⟨0, 95, 100, false⟩
  | 21 => ⟨0, 95, 119, false⟩
  | 22 => ⟨0, 117, 118, false⟩
  | 23 => ⟨0, 117, 35, true⟩
  | 25 => ⟨0, 115, 92, true⟩
  | 27 => ⟨0, 0, 112, true⟩
  | 28 => ⟨0, 27, 112, false⟩
  | 32 => ⟨0, 108, 59, true⟩
  | 35 => ⟨0, 104, 0, false⟩
  | 39 => ⟨0, 56, 100, true⟩
  | 48 => ⟨0, 56, 0, true⟩
  | 51 => ⟨0, 56, 49, false⟩
  | 55 => ⟨0, 0, 57, false⟩
  | 56 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 140 140 := by
  apply W101Side28.packRows labels 56 69 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 140) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c480448d741141

#print axioms W101.JoinedFrame.Board_c480448d741141.tiles

namespace W101.JoinedFrame.Board_c24041435a81302
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 9, 10, 13, 20, 22, 24, 25, 27, 29, 30, 35, 37, 43, 51, 54, 59, 60}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 123, 124, true⟩
  | 9 => ⟨0, 114, 96, true⟩
  | 10 => ⟨0, 114, 51, false⟩
  | 13 => ⟨0, 112, 37, true⟩
  | 20 => ⟨0, 103, 106, true⟩
  | 22 => ⟨0, 103, 127, true⟩
  | 24 => ⟨0, 125, 37, false⟩
  | 25 => ⟨0, 125, 124, true⟩
  | 27 => ⟨0, 123, 96, true⟩
  | 29 => ⟨0, 0, 120, true⟩
  | 30 => ⟨0, 29, 120, false⟩
  | 35 => ⟨0, 114, 61, false⟩
  | 37 => ⟨0, 112, 0, false⟩
  | 43 => ⟨0, 60, 106, true⟩
  | 51 => ⟨0, 60, 0, false⟩
  | 54 => ⟨0, 60, 51, true⟩
  | 59 => ⟨0, 0, 61, false⟩
  | 60 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 150 150 := by
  apply W101Side28.packRows labels 60 74 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 150) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c24041435a81302

#print axioms W101.JoinedFrame.Board_c24041435a81302.tiles

namespace W101.JoinedFrame.Board_c2201110ce902502
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 9, 11, 14, 21, 24, 26, 27, 28, 31, 32, 37, 41, 45, 54, 58, 63, 64}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 131, 132, true⟩
  | 9 => ⟨0, 122, 104, true⟩
  | 11 => ⟨0, 122, 55, true⟩
  | 14 => ⟨0, 118, 41, false⟩
  | 21 => ⟨0, 109, 114, false⟩
  | 24 => ⟨0, 109, 135, true⟩
  | 26 => ⟨0, 133, 41, false⟩
  | 27 => ⟨0, 133, 132, true⟩
  | 28 => ⟨0, 131, 104, false⟩
  | 31 => ⟨0, 0, 128, true⟩
  | 32 => ⟨0, 31, 128, false⟩
  | 37 => ⟨0, 122, 67, false⟩
  | 41 => ⟨0, 118, 0, false⟩
  | 45 => ⟨0, 64, 114, true⟩
  | 54 => ⟨0, 64, 0, true⟩
  | 58 => ⟨0, 64, 55, true⟩
  | 63 => ⟨0, 0, 65, false⟩
  | 64 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 160 160 := by
  apply W101Side28.packRows labels 64 79 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 160) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c2201110ce902502

#print axioms W101.JoinedFrame.Board_c2201110ce902502.tiles

namespace W101.JoinedFrame.Board_c2401090ce901502
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 9, 11, 13, 21, 24, 26, 27, 28, 31, 32, 37, 40, 45, 55, 58, 63, 64}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 131, 132, true⟩
  | 9 => ⟨0, 122, 104, true⟩
  | 11 => ⟨0, 122, 55, true⟩
  | 13 => ⟨0, 120, 41, true⟩
  | 21 => ⟨0, 109, 114, false⟩
  | 24 => ⟨0, 109, 135, true⟩
  | 26 => ⟨0, 133, 41, false⟩
  | 27 => ⟨0, 133, 132, true⟩
  | 28 => ⟨0, 131, 104, false⟩
  | 31 => ⟨0, 0, 128, true⟩
  | 32 => ⟨0, 31, 128, false⟩
  | 37 => ⟨0, 122, 67, false⟩
  | 40 => ⟨0, 120, 0, true⟩
  | 45 => ⟨0, 64, 114, true⟩
  | 55 => ⟨0, 64, 0, false⟩
  | 58 => ⟨0, 64, 55, true⟩
  | 63 => ⟨0, 0, 65, false⟩
  | 64 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 160 160 := by
  apply W101Side28.packRows labels 64 79 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 160) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c2401090ce901502

#print axioms W101.JoinedFrame.Board_c2401090ce901502.tiles

namespace W101.JoinedFrame.Board_c24010a0cb602882
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 8, 12, 14, 22, 23, 25, 26, 28, 31, 32, 38, 40, 45, 55, 58, 63, 64}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 131, 134, true⟩
  | 8 => ⟨0, 122, 106, false⟩
  | 12 => ⟨0, 122, 55, false⟩
  | 14 => ⟨0, 120, 41, false⟩
  | 22 => ⟨0, 109, 114, true⟩
  | 23 => ⟨0, 109, 137, false⟩
  | 25 => ⟨0, 135, 41, true⟩
  | 26 => ⟨0, 133, 134, false⟩
  | 28 => ⟨0, 131, 106, false⟩
  | 31 => ⟨0, 0, 128, true⟩
  | 32 => ⟨0, 31, 128, false⟩
  | 38 => ⟨0, 122, 67, true⟩
  | 40 => ⟨0, 120, 0, true⟩
  | 45 => ⟨0, 64, 114, true⟩
  | 55 => ⟨0, 64, 0, false⟩
  | 58 => ⟨0, 64, 55, true⟩
  | 63 => ⟨0, 0, 65, false⟩
  | 64 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 160 160 := by
  apply W101Side28.packRows labels 64 79 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 160) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.JoinedFrame.Board_c24010a0cb602882

#print axioms W101.JoinedFrame.Board_c24010a0cb602882.tiles

namespace W101.JoinedFrame.Board_c12004220caa808902
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 9, 12, 16, 24, 26, 28, 30, 32, 35, 36, 42, 46, 51, 62, 65, 71, 72}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 147, 150, true⟩
  | 9 => ⟨0, 138, 118, true⟩
  | 12 => ⟨0, 138, 63, false⟩
  | 16 => ⟨0, 134, 47, false⟩
  | 24 => ⟨0, 123, 128, true⟩
  | 26 => ⟨0, 123, 153, true⟩
  | 28 => ⟨0, 151, 47, false⟩
  | 30 => ⟨0, 149, 150, false⟩
  | 32 => ⟨0, 147, 118, false⟩
  | 35 => ⟨0, 0, 144, true⟩
  | 36 => ⟨0, 35, 144, false⟩
  | 42 => ⟨0, 138, 75, true⟩
  | 46 => ⟨0, 134, 0, true⟩
  | 51 => ⟨0, 72, 128, true⟩
  | 62 => ⟨0, 72, 0, true⟩
  | 65 => ⟨0, 72, 63, false⟩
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

end W101.JoinedFrame.Board_c12004220caa808902

#print axioms W101.JoinedFrame.Board_c12004220caa808902.tiles
