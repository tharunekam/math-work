import W101Tables

/-! Physical square tilings from the free-frame catalogue at 00d9ccba51293d5553be858292fb78d1dd1d8a07. -/

namespace W101.FreeFrame.Board_30180c04030080406020180
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 9, 18, 26, 27, 35, 44, 53, 54, 63, 71, 72, 80, 81, 89, 90}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 90, 54, true⟩
  | 9 => ⟨0, 98, 54, false⟩
  | 18 => ⟨0, 108, 44, true⟩
  | 26 => ⟨0, 126, 44, false⟩
  | 27 => ⟨0, 126, 70, true⟩
  | 35 => ⟨0, 90, 63, false⟩
  | 44 => ⟨0, 108, 0, false⟩
  | 53 => ⟨0, 55, 0, true⟩
  | 54 => ⟨0, 0, 0, false⟩
  | 63 => ⟨0, 90, 98, true⟩
  | 71 => ⟨0, 90, 162, true⟩
  | 72 => ⟨0, 161, 162, false⟩
  | 80 => ⟨0, 153, 0, false⟩
  | 81 => ⟨0, 153, 80, true⟩
  | 89 => ⟨0, 0, 145, false⟩
  | 90 => ⟨0, 0, 54, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 234 234 := by
  apply W101Side28.packRows labels 90 116 row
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

end W101.FreeFrame.Board_30180c04030080406020180

#print axioms W101.FreeFrame.Board_30180c04030080406020180.tiles

namespace W101.FreeFrame.Board_c0300c0200c01004030080300
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {9, 10, 20, 29, 30, 39, 49, 59, 60, 70, 79, 80, 89, 90, 99, 100}

private def row : ℕ → Entry 0
  | 9 => ⟨0, 100, 60, true⟩
  | 10 => ⟨0, 109, 60, false⟩
  | 20 => ⟨0, 120, 49, true⟩
  | 29 => ⟨0, 140, 49, false⟩
  | 30 => ⟨0, 140, 78, true⟩
  | 39 => ⟨0, 100, 70, false⟩
  | 49 => ⟨0, 120, 0, false⟩
  | 59 => ⟨0, 61, 0, true⟩
  | 60 => ⟨0, 0, 0, false⟩
  | 70 => ⟨0, 100, 109, true⟩
  | 79 => ⟨0, 100, 180, true⟩
  | 80 => ⟨0, 179, 180, false⟩
  | 89 => ⟨0, 170, 0, false⟩
  | 90 => ⟨0, 170, 89, true⟩
  | 99 => ⟨0, 0, 161, false⟩
  | 100 => ⟨0, 0, 60, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 260 260 := by
  apply W101Side28.packRows labels 100 129 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 260) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end W101.FreeFrame.Board_c0300c0200c01004030080300

#print axioms W101.FreeFrame.Board_c0300c0200c01004030080300.tiles

namespace W101.FreeFrame.Board_30180c02030100806010180
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {8, 9, 17, 26, 27, 36, 45, 53, 54, 62, 71, 72, 80, 81, 89, 90}

private def row : ℕ → Entry 0
  | 8 => ⟨0, 90, 54, true⟩
  | 9 => ⟨0, 98, 54, false⟩
  | 17 => ⟨0, 108, 46, false⟩
  | 26 => ⟨0, 126, 46, false⟩
  | 27 => ⟨0, 126, 72, true⟩
  | 36 => ⟨0, 90, 63, true⟩
  | 45 => ⟨0, 108, 0, true⟩
  | 53 => ⟨0, 55, 0, true⟩
  | 54 => ⟨0, 0, 0, false⟩
  | 62 => ⟨0, 90, 100, false⟩
  | 71 => ⟨0, 90, 162, true⟩
  | 72 => ⟨0, 161, 162, false⟩
  | 80 => ⟨0, 153, 0, false⟩
  | 81 => ⟨0, 153, 80, true⟩
  | 89 => ⟨0, 0, 145, false⟩
  | 90 => ⟨0, 0, 54, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 234 234 := by
  apply W101Side28.packRows labels 90 116 row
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

end W101.FreeFrame.Board_30180c02030100806010180

#print axioms W101.FreeFrame.Board_30180c02030100806010180.tiles
