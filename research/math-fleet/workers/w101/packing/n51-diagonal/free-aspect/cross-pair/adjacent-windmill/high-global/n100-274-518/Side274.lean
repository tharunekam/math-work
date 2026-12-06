import W101Tables

/-! A concrete 274-square using fifty distinct oblongs in the first hundred.
The exact 518-square complement is sufficient for the registered H2. -/
namespace W101.Side274
open OblongCertificate W101Shelf OMA.S_mo_314229

def labels : Finset ℕ := {2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 43, 46, 47, 48, 49, 50, 51, 52, 53, 57, 59, 60, 62, 76, 78, 79}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 224, 46, true⟩
  | 3 => ⟨0, 29, 192, true⟩
  | 4 => ⟨0, 139, 72, false⟩
  | 5 => ⟨0, 83, 207, false⟩
  | 7 => ⟨0, 171, 39, false⟩
  | 8 => ⟨0, 179, 230, false⟩
  | 9 => ⟨0, 20, 186, true⟩
  | 10 => ⟨0, 97, 196, true⟩
  | 11 => ⟨0, 20, 196, false⟩
  | 12 => ⟨0, 52, 223, true⟩
  | 13 => ⟨0, 212, 163, true⟩
  | 14 => ⟨0, 83, 192, true⟩
  | 15 => ⟨0, 0, 207, true⟩
  | 16 => ⟨0, 15, 207, false⟩
  | 17 => ⟨0, 121, 59, false⟩
  | 18 => ⟨0, 89, 207, true⟩
  | 19 => ⟨0, 64, 192, true⟩
  | 20 => ⟨0, 0, 186, true⟩
  | 23 => ⟨0, 121, 76, true⟩
  | 24 => ⟨0, 64, 212, false⟩
  | 25 => ⟨0, 188, 213, false⟩
  | 27 => ⟨0, 144, 72, true⟩
  | 28 => ⟨0, 0, 158, false⟩
  | 29 => ⟨0, 107, 196, true⟩
  | 31 => ⟨0, 32, 192, false⟩
  | 32 => ⟨0, 139, 39, true⟩
  | 33 => ⟨0, 64, 158, true⟩
  | 34 => ⟨0, 29, 158, false⟩
  | 35 => ⟨0, 179, 238, true⟩
  | 36 => ⟨0, 188, 177, false⟩
  | 37 => ⟨0, 52, 236, true⟩
  | 38 => ⟨0, 97, 158, false⟩
  | 39 => ⟨0, 139, 0, false⟩
  | 41 => ⟨0, 79, 59, false⟩
  | 43 => ⟨0, 136, 230, true⟩
  | 46 => ⟨0, 179, 0, false⟩
  | 47 => ⟨0, 89, 226, true⟩
  | 48 => ⟨0, 226, 0, true⟩
  | 49 => ⟨0, 225, 163, true⟩
  | 50 => ⟨0, 224, 49, true⟩
  | 51 => ⟨0, 0, 223, false⟩
  | 52 => ⟨0, 136, 177, true⟩
  | 53 => ⟨0, 171, 46, true⟩
  | 57 => ⟨0, 79, 100, true⟩
  | 59 => ⟨0, 79, 0, false⟩
  | 60 => ⟨0, 214, 213, true⟩
  | 62 => ⟨0, 212, 100, true⟩
  | 76 => ⟨0, 136, 100, true⟩
  | 78 => ⟨0, 0, 0, false⟩
  | 79 => ⟨0, 0, 78, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 274 274 := by
  apply W101Side28.packRows labels 79 136 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 274) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem labels_subset : labels ⊆ Finset.Icc 1 100 := by
  decide +kernel

theorem finish (other : Packing (Finset.Icc 1 100 \ labels) 518 518) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (N := 100) (a := 136) (b := 258) labels labels_subset packing other

end W101.Side274

#print axioms W101.Side274.tiles
#print axioms W101.Side274.finish
