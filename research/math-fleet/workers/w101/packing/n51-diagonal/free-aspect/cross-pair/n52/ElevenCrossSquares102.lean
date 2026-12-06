import W101Tables

/-! Eleven side-102 oblong squares obtained by combining two rectangular tilings
with two single oblongs. The coordinates were independently replayed in
eleven-102-board-coordinates.json (09f41b40a659cbac82f9cfe7baca080eecd8a7b5).
Each finish theorem takes the complementary side-198 packing and produces
the registered N=52 coordinate witness. -/

namespace W101.CrossSide102
open OblongCertificate W101Shelf OMA.S_mo_314229

namespace Inventory6000024797eff
def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 20, 21, 22, 23, 27, 30, 50, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 34, 37, true⟩
  | 2 => ⟨0, 81, 79, false⟩
  | 3 => ⟨0, 80, 81, false⟩
  | 4 => ⟨0, 84, 79, true⟩
  | 5 => ⟨0, 80, 84, true⟩
  | 6 => ⟨0, 27, 22, false⟩
  | 7 => ⟨0, 81, 71, true⟩
  | 8 => ⟨0, 72, 81, true⟩
  | 10 => ⟨0, 24, 28, true⟩
  | 11 => ⟨0, 24, 39, true⟩
  | 12 => ⟨0, 72, 90, false⟩
  | 13 => ⟨0, 88, 71, false⟩
  | 14 => ⟨0, 35, 37, false⟩
  | 15 => ⟨0, 34, 22, false⟩
  | 17 => ⟨0, 85, 84, true⟩
  | 20 => ⟨0, 81, 51, false⟩
  | 21 => ⟨0, 50, 81, false⟩
  | 22 => ⟨0, 27, 0, false⟩
  | 23 => ⟨0, 0, 28, false⟩
  | 27 => ⟨0, 0, 0, true⟩
  | 30 => ⟨0, 50, 51, false⟩
  | 50 => ⟨0, 0, 51, true⟩
  | 51 => ⟨0, 50, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 51 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory6000024797eff

namespace Inventory9000007d0f7ff
def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 21, 23, 24, 25, 26, 27, 49, 52}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 88, 86, false⟩
  | 2 => ⟨0, 31, 35, true⟩
  | 3 => ⟨0, 77, 76, false⟩
  | 4 => ⟨0, 31, 38, false⟩
  | 5 => ⟨0, 27, 21, false⟩
  | 6 => ⟨0, 25, 35, true⟩
  | 7 => ⟨0, 73, 79, false⟩
  | 8 => ⟨0, 25, 26, true⟩
  | 9 => ⟨0, 81, 76, true⟩
  | 10 => ⟨0, 25, 42, false⟩
  | 11 => ⟨0, 90, 76, false⟩
  | 13 => ⟨0, 36, 38, true⟩
  | 14 => ⟨0, 88, 87, true⟩
  | 15 => ⟨0, 73, 86, true⟩
  | 16 => ⟨0, 33, 21, true⟩
  | 21 => ⟨0, 27, 0, false⟩
  | 23 => ⟨0, 49, 79, false⟩
  | 24 => ⟨0, 77, 52, false⟩
  | 25 => ⟨0, 0, 26, true⟩
  | 26 => ⟨0, 0, 0, false⟩
  | 27 => ⟨0, 49, 52, false⟩
  | 49 => ⟨0, 0, 52, true⟩
  | 52 => ⟨0, 49, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 52 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory9000007d0f7ff

namespace Inventory600000cf17ebd
def labels : Finset ℕ := {1, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 17, 21, 22, 23, 24, 27, 28, 50, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 34, 37, true⟩
  | 3 => ⟨0, 78, 73, true⟩
  | 4 => ⟨0, 77, 68, true⟩
  | 5 => ⟨0, 71, 68, false⟩
  | 6 => ⟨0, 27, 22, false⟩
  | 8 => ⟨0, 81, 68, true⟩
  | 10 => ⟨0, 24, 28, true⟩
  | 11 => ⟨0, 24, 39, true⟩
  | 12 => ⟨0, 89, 51, false⟩
  | 13 => ⟨0, 89, 63, true⟩
  | 14 => ⟨0, 35, 37, false⟩
  | 15 => ⟨0, 34, 22, false⟩
  | 17 => ⟨0, 71, 51, false⟩
  | 21 => ⟨0, 50, 51, true⟩
  | 22 => ⟨0, 27, 0, false⟩
  | 23 => ⟨0, 0, 28, false⟩
  | 24 => ⟨0, 78, 77, true⟩
  | 27 => ⟨0, 0, 0, true⟩
  | 28 => ⟨0, 50, 73, true⟩
  | 50 => ⟨0, 0, 51, true⟩
  | 51 => ⟨0, 50, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 51 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory600000cf17ebd

namespace Inventory600000cf17ddf
def labels : Finset ℕ := {1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 17, 21, 22, 23, 24, 27, 28, 50, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 34, 37, true⟩
  | 2 => ⟨0, 24, 28, false⟩
  | 3 => ⟨0, 78, 73, true⟩
  | 4 => ⟨0, 77, 68, true⟩
  | 5 => ⟨0, 71, 68, false⟩
  | 7 => ⟨0, 27, 22, true⟩
  | 8 => ⟨0, 81, 68, true⟩
  | 9 => ⟨0, 24, 30, false⟩
  | 11 => ⟨0, 24, 39, true⟩
  | 12 => ⟨0, 89, 51, false⟩
  | 13 => ⟨0, 89, 63, true⟩
  | 14 => ⟨0, 35, 37, false⟩
  | 15 => ⟨0, 34, 22, false⟩
  | 17 => ⟨0, 71, 51, false⟩
  | 21 => ⟨0, 50, 51, true⟩
  | 22 => ⟨0, 27, 0, false⟩
  | 23 => ⟨0, 0, 28, false⟩
  | 24 => ⟨0, 78, 77, true⟩
  | 27 => ⟨0, 0, 0, true⟩
  | 28 => ⟨0, 50, 73, true⟩
  | 50 => ⟨0, 0, 51, true⟩
  | 51 => ⟨0, 50, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 51 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory600000cf17ddf

namespace Inventory6000024ae7f77
def labels : Finset ℕ := {1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 22, 24, 27, 30, 50, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 19, 42, true⟩
  | 2 => ⟨0, 87, 86, false⟩
  | 3 => ⟨0, 77, 75, true⟩
  | 5 => ⟨0, 14, 38, true⟩
  | 6 => ⟨0, 14, 44, true⟩
  | 7 => ⟨0, 72, 79, false⟩
  | 9 => ⟨0, 20, 42, false⟩
  | 10 => ⟨0, 80, 75, true⟩
  | 11 => ⟨0, 19, 30, true⟩
  | 12 => ⟨0, 90, 75, true⟩
  | 13 => ⟨0, 0, 38, false⟩
  | 14 => ⟨0, 87, 88, false⟩
  | 15 => ⟨0, 72, 86, true⟩
  | 18 => ⟨0, 0, 20, false⟩
  | 19 => ⟨0, 0, 0, true⟩
  | 20 => ⟨0, 30, 30, true⟩
  | 22 => ⟨0, 50, 79, true⟩
  | 24 => ⟨0, 77, 51, false⟩
  | 27 => ⟨0, 50, 51, true⟩
  | 30 => ⟨0, 19, 0, false⟩
  | 50 => ⟨0, 0, 51, true⟩
  | 51 => ⟨0, 50, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 51 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory6000024ae7f77

namespace Inventory9000024b6dbbb
def labels : Finset ℕ := {1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 18, 19, 21, 22, 24, 27, 30, 49, 52}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 31, 37, false⟩
  | 2 => ⟨0, 87, 68, true⟩
  | 4 => ⟨0, 31, 38, false⟩
  | 5 => ⟨0, 25, 37, false⟩
  | 6 => ⟨0, 27, 21, true⟩
  | 8 => ⟨0, 25, 28, true⟩
  | 9 => ⟨0, 79, 71, false⟩
  | 10 => ⟨0, 25, 42, false⟩
  | 12 => ⟨0, 89, 68, false⟩
  | 13 => ⟨0, 36, 38, true⟩
  | 15 => ⟨0, 87, 52, true⟩
  | 16 => ⟨0, 33, 21, true⟩
  | 18 => ⟨0, 69, 52, true⟩
  | 19 => ⟨0, 49, 52, false⟩
  | 21 => ⟨0, 27, 0, false⟩
  | 22 => ⟨0, 79, 80, false⟩
  | 24 => ⟨0, 0, 28, false⟩
  | 27 => ⟨0, 0, 0, true⟩
  | 30 => ⟨0, 49, 71, true⟩
  | 49 => ⟨0, 0, 52, true⟩
  | 52 => ⟨0, 49, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 52 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory9000024b6dbbb

namespace Inventory900002237ffd7
def labels : Finset ℕ := {1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 26, 30, 49, 52}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 12, 36, false⟩
  | 2 => ⟨0, 87, 68, true⟩
  | 3 => ⟨0, 23, 26, false⟩
  | 5 => ⟨0, 31, 29, true⟩
  | 7 => ⟨0, 23, 29, false⟩
  | 8 => ⟨0, 27, 21, false⟩
  | 9 => ⟨0, 79, 71, false⟩
  | 10 => ⟨0, 12, 26, false⟩
  | 11 => ⟨0, 0, 26, false⟩
  | 12 => ⟨0, 89, 68, false⟩
  | 13 => ⟨0, 36, 21, true⟩
  | 14 => ⟨0, 0, 37, true⟩
  | 15 => ⟨0, 87, 52, true⟩
  | 16 => ⟨0, 14, 36, false⟩
  | 17 => ⟨0, 31, 35, false⟩
  | 18 => ⟨0, 69, 52, true⟩
  | 19 => ⟨0, 49, 52, false⟩
  | 21 => ⟨0, 27, 0, false⟩
  | 22 => ⟨0, 79, 80, false⟩
  | 26 => ⟨0, 0, 0, false⟩
  | 30 => ⟨0, 49, 71, true⟩
  | 49 => ⟨0, 0, 52, true⟩
  | 52 => ⟨0, 49, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 52 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory900002237ffd7

namespace Inventory6000104a7bd77
def labels : Finset ℕ := {1, 2, 3, 5, 6, 7, 9, 11, 12, 13, 14, 16, 17, 18, 19, 22, 24, 27, 33, 50, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 83, 68, true⟩
  | 2 => ⟨0, 35, 37, true⟩
  | 3 => ⟨0, 25, 27, true⟩
  | 5 => ⟨0, 96, 70, false⟩
  | 6 => ⟨0, 96, 75, true⟩
  | 7 => ⟨0, 28, 23, true⟩
  | 9 => ⟨0, 25, 31, false⟩
  | 11 => ⟨0, 25, 40, false⟩
  | 12 => ⟨0, 83, 70, false⟩
  | 13 => ⟨0, 37, 37, true⟩
  | 14 => ⟨0, 35, 23, false⟩
  | 16 => ⟨0, 68, 51, true⟩
  | 17 => ⟨0, 50, 51, false⟩
  | 18 => ⟨0, 84, 51, true⟩
  | 19 => ⟨0, 83, 82, true⟩
  | 22 => ⟨0, 28, 0, true⟩
  | 24 => ⟨0, 0, 27, false⟩
  | 27 => ⟨0, 0, 0, false⟩
  | 33 => ⟨0, 50, 68, true⟩
  | 50 => ⟨0, 0, 51, true⟩
  | 51 => ⟨0, 50, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 51 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory6000104a7bd77

namespace Inventory90000846bdecf
def labels : Finset ℕ := {1, 2, 3, 4, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 27, 32, 49, 52}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 34, 39, true⟩
  | 2 => ⟨0, 82, 70, false⟩
  | 3 => ⟨0, 23, 28, false⟩
  | 4 => ⟨0, 85, 68, false⟩
  | 7 => ⟨0, 27, 23, true⟩
  | 8 => ⟨0, 82, 72, true⟩
  | 10 => ⟨0, 23, 31, false⟩
  | 11 => ⟨0, 23, 41, false⟩
  | 12 => ⟨0, 90, 68, true⟩
  | 13 => ⟨0, 35, 39, false⟩
  | 15 => ⟨0, 34, 23, true⟩
  | 16 => ⟨0, 85, 52, false⟩
  | 17 => ⟨0, 68, 52, true⟩
  | 18 => ⟨0, 49, 52, false⟩
  | 20 => ⟨0, 82, 81, true⟩
  | 22 => ⟨0, 27, 0, true⟩
  | 23 => ⟨0, 0, 28, true⟩
  | 27 => ⟨0, 0, 0, true⟩
  | 32 => ⟨0, 49, 70, false⟩
  | 49 => ⟨0, 0, 52, true⟩
  | 52 => ⟨0, 49, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 52 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory90000846bdecf

namespace Inventory9000082cbdd77
def labels : Finset ℕ := {1, 2, 3, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 18, 20, 23, 24, 26, 32, 49, 52}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 33, 39, false⟩
  | 2 => ⟨0, 24, 27, true⟩
  | 3 => ⟨0, 82, 70, true⟩
  | 5 => ⟨0, 85, 68, true⟩
  | 6 => ⟨0, 26, 24, false⟩
  | 7 => ⟨0, 82, 74, false⟩
  | 9 => ⟨0, 24, 30, true⟩
  | 11 => ⟨0, 24, 40, true⟩
  | 12 => ⟨0, 90, 68, true⟩
  | 13 => ⟨0, 35, 39, false⟩
  | 15 => ⟨0, 33, 24, false⟩
  | 16 => ⟨0, 85, 52, false⟩
  | 17 => ⟨0, 68, 52, true⟩
  | 18 => ⟨0, 49, 52, false⟩
  | 20 => ⟨0, 82, 81, true⟩
  | 23 => ⟨0, 26, 0, true⟩
  | 24 => ⟨0, 0, 27, true⟩
  | 26 => ⟨0, 0, 0, true⟩
  | 32 => ⟨0, 49, 70, false⟩
  | 49 => ⟨0, 0, 52, true⟩
  | 52 => ⟨0, 49, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 52 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory9000082cbdd77

namespace Inventory9000018e67b77
def labels : Finset ℕ := {1, 2, 3, 5, 6, 7, 9, 10, 12, 13, 14, 15, 18, 19, 22, 23, 24, 28, 29, 49, 52}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 88, 87, true⟩
  | 2 => ⟨0, 78, 77, true⟩
  | 3 => ⟨0, 15, 38, false⟩
  | 5 => ⟨0, 19, 36, false⟩
  | 6 => ⟨0, 19, 29, true⟩
  | 7 => ⟨0, 72, 80, false⟩
  | 9 => ⟨0, 80, 77, true⟩
  | 10 => ⟨0, 15, 41, true⟩
  | 12 => ⟨0, 89, 77, false⟩
  | 13 => ⟨0, 88, 89, false⟩
  | 14 => ⟨0, 0, 38, false⟩
  | 15 => ⟨0, 72, 87, false⟩
  | 18 => ⟨0, 0, 20, false⟩
  | 19 => ⟨0, 0, 0, true⟩
  | 22 => ⟨0, 49, 80, false⟩
  | 23 => ⟨0, 25, 29, false⟩
  | 24 => ⟨0, 78, 52, true⟩
  | 28 => ⟨0, 49, 52, false⟩
  | 29 => ⟨0, 19, 0, false⟩
  | 49 => ⟨0, 0, 52, true⟩
  | 52 => ⟨0, 49, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 102 102 := by
  apply W101Side28.packRows labels 52 50 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 102) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 52 \ labels) 198 198) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 50) (b := 98) labels (by decide) packing other

end Inventory9000018e67b77

end W101.CrossSide102

#print axioms W101.CrossSide102.Inventory6000024797eff.tiles
#print axioms W101.CrossSide102.Inventory6000024797eff.finish
#print axioms W101.CrossSide102.Inventory9000007d0f7ff.tiles
#print axioms W101.CrossSide102.Inventory9000007d0f7ff.finish
#print axioms W101.CrossSide102.Inventory600000cf17ebd.tiles
#print axioms W101.CrossSide102.Inventory600000cf17ebd.finish
#print axioms W101.CrossSide102.Inventory600000cf17ddf.tiles
#print axioms W101.CrossSide102.Inventory600000cf17ddf.finish
#print axioms W101.CrossSide102.Inventory6000024ae7f77.tiles
#print axioms W101.CrossSide102.Inventory6000024ae7f77.finish
#print axioms W101.CrossSide102.Inventory9000024b6dbbb.tiles
#print axioms W101.CrossSide102.Inventory9000024b6dbbb.finish
#print axioms W101.CrossSide102.Inventory900002237ffd7.tiles
#print axioms W101.CrossSide102.Inventory900002237ffd7.finish
#print axioms W101.CrossSide102.Inventory6000104a7bd77.tiles
#print axioms W101.CrossSide102.Inventory6000104a7bd77.finish
#print axioms W101.CrossSide102.Inventory90000846bdecf.tiles
#print axioms W101.CrossSide102.Inventory90000846bdecf.finish
#print axioms W101.CrossSide102.Inventory9000082cbdd77.tiles
#print axioms W101.CrossSide102.Inventory9000082cbdd77.finish
#print axioms W101.CrossSide102.Inventory9000018e67b77.tiles
#print axioms W101.CrossSide102.Inventory9000018e67b77.finish
