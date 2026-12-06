/-!
# Two square tilings obtained by replacing the 104 by 52 domino

The integer placements are the W101 construction in
`n51-diagonal/macro52-two-physical-square-witnesses.json`. The 224-square
has area complementary to a 504-square at prefix 96. The theorem `finish`
connects that remaining placement directly to the registered coordinate goal.
-/

namespace W101Macro52
open OblongCertificate W101Shelf OMA.S_mo_314229

namespace Square136

def labels : Finset ℕ := {3, 4, 7, 8, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 39, 40, 43, 44}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 0, 108, true⟩
  | 4 => ⟨0, 3, 108, false⟩
  | 7 => ⟨0, 0, 92, false⟩
  | 8 => ⟨0, 0, 99, true⟩
  | 11 => ⟨0, 32, 52, true⟩
  | 12 => ⟨0, 43, 52, false⟩
  | 14 => ⟨0, 32, 16, false⟩
  | 15 => ⟨0, 32, 0, true⟩
  | 16 => ⟨0, 102, 35, true⟩
  | 17 => ⟨0, 118, 35, false⟩
  | 19 => ⟨0, 8, 92, true⟩
  | 20 => ⟨0, 27, 92, false⟩
  | 21 => ⟨0, 32, 30, true⟩
  | 22 => ⟨0, 53, 30, false⟩
  | 23 => ⟨0, 0, 112, true⟩
  | 24 => ⟨0, 23, 112, false⟩
  | 25 => ⟨0, 76, 27, false⟩
  | 26 => ⟨0, 76, 0, true⟩
  | 27 => ⟨0, 0, 64, true⟩
  | 28 => ⟨0, 27, 64, false⟩
  | 29 => ⟨0, 47, 0, true⟩
  | 31 => ⟨0, 0, 0, false⟩
  | 32 => ⟨0, 0, 31, true⟩
  | 34 => ⟨0, 102, 0, true⟩
  | 39 => ⟨0, 56, 52, true⟩
  | 40 => ⟨0, 95, 52, false⟩
  | 43 => ⟨0, 48, 92, true⟩
  | 44 => ⟨0, 91, 92, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def packing : Packing labels 136 136 := by
  apply W101Side28.packRows labels 44 67 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 136) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

end Square136

namespace Square224

def labels : Finset ℕ := {7, 8, 11, 12, 14, 15, 16, 17, 21, 22, 25, 26, 27, 28, 29, 31, 32, 34, 39, 40, 47, 48, 63, 64, 67, 68, 87, 88}

private def row : ℕ → Entry 0
  | 7 => ⟨0, 88, 160, false⟩
  | 8 => ⟨0, 88, 167, true⟩
  | 11 => ⟨0, 120, 52, true⟩
  | 12 => ⟨0, 131, 52, false⟩
  | 14 => ⟨0, 120, 16, false⟩
  | 15 => ⟨0, 120, 0, true⟩
  | 16 => ⟨0, 190, 35, true⟩
  | 17 => ⟨0, 206, 35, false⟩
  | 21 => ⟨0, 120, 30, true⟩
  | 22 => ⟨0, 141, 30, false⟩
  | 25 => ⟨0, 164, 27, false⟩
  | 26 => ⟨0, 164, 0, true⟩
  | 27 => ⟨0, 88, 64, true⟩
  | 28 => ⟨0, 115, 64, false⟩
  | 29 => ⟨0, 135, 0, true⟩
  | 31 => ⟨0, 88, 0, false⟩
  | 32 => ⟨0, 88, 31, true⟩
  | 34 => ⟨0, 190, 0, true⟩
  | 39 => ⟨0, 144, 52, true⟩
  | 40 => ⟨0, 183, 52, false⟩
  | 47 => ⟨0, 0, 176, true⟩
  | 48 => ⟨0, 47, 176, false⟩
  | 63 => ⟨0, 96, 160, true⟩
  | 64 => ⟨0, 159, 160, false⟩
  | 67 => ⟨0, 88, 92, true⟩
  | 68 => ⟨0, 155, 92, false⟩
  | 87 => ⟨0, 0, 0, false⟩
  | 88 => ⟨0, 0, 87, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def packing : Packing labels 224 224 := by
  apply W101Side28.packRows labels 88 111 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 224) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

set_option maxRecDepth 100000 in
theorem finish (other : Packing (Finset.Icc 1 96 \ labels) 504 504) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 111) (b := 251) labels (by decide +kernel) packing other

end Square224

end W101Macro52

#print axioms W101Macro52.Square136.packing
#print axioms W101Macro52.Square136.tiles
#print axioms W101Macro52.Square224.packing
#print axioms W101Macro52.Square224.tiles
#print axioms W101Macro52.Square224.finish
