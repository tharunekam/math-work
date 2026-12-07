import W101Tables

/-! Explicit staggered-band square witnesses for the first 50 or 51 oblongs.
The original coordinate and cell replays are archived in short-complements-coordinates.json. -/
namespace W101.Staggered
open OblongCertificate W101Shelf OMA.S_mo_314229

namespace Inventory5a9dbb3ffffff

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 32, 33, 34, 36, 37, 39, 40, 41, 44, 46, 48, 49, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 145, 137, true⟩
  | 2 => ⟨0, 22, 61, true⟩
  | 3 => ⟨0, 37, 45, false⟩
  | 4 => ⟨0, 140, 135, false⟩
  | 5 => ⟨0, 140, 146, true⟩
  | 6 => ⟨0, 140, 139, true⟩
  | 7 => ⟨0, 130, 21, false⟩
  | 8 => ⟨0, 130, 28, true⟩
  | 9 => ⟨0, 146, 137, false⟩
  | 10 => ⟨0, 134, 125, false⟩
  | 11 => ⟨0, 145, 125, true⟩
  | 12 => ⟨0, 24, 36, false⟩
  | 13 => ⟨0, 116, 21, false⟩
  | 14 => ⟨0, 52, 132, true⟩
  | 15 => ⟨0, 66, 132, false⟩
  | 16 => ⟨0, 24, 48, false⟩
  | 17 => ⟨0, 122, 135, false⟩
  | 18 => ⟨0, 33, 132, false⟩
  | 19 => ⟨0, 22, 64, true⟩
  | 20 => ⟨0, 156, 125, true⟩
  | 21 => ⟨0, 116, 0, false⟩
  | 22 => ⟨0, 0, 61, true⟩
  | 23 => ⟨0, 122, 152, true⟩
  | 24 => ⟨0, 0, 36, true⟩
  | 25 => ⟨0, 0, 150, true⟩
  | 26 => ⟨0, 25, 150, false⟩
  | 29 => ⟨0, 52, 147, false⟩
  | 30 => ⟨0, 145, 146, false⟩
  | 32 => ⟨0, 0, 118, false⟩
  | 33 => ⟨0, 0, 84, true⟩
  | 34 => ⟨0, 81, 0, false⟩
  | 36 => ⟨0, 0, 0, false⟩
  | 37 => ⟨0, 138, 0, false⟩
  | 39 => ⟨0, 41, 45, false⟩
  | 40 => ⟨0, 82, 135, true⟩
  | 41 => ⟨0, 134, 84, false⟩
  | 44 => ⟨0, 37, 0, true⟩
  | 46 => ⟨0, 130, 37, true⟩
  | 48 => ⟨0, 33, 84, false⟩
  | 49 => ⟨0, 81, 34, true⟩
  | 51 => ⟨0, 82, 84, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 51 87 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 176) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 51 \ labels) 126 126) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 62) labels (by decide) packing other

end Inventory5a9dbb3ffffff

namespace Inventory26a7fbfbfefcf

def labels : Finset ℕ := {1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 42, 44, 46, 47, 50}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 56, 146, true⟩
  | 2 => ⟨0, 129, 127, true⟩
  | 3 => ⟨0, 140, 144, false⟩
  | 4 => ⟨0, 125, 32, true⟩
  | 7 => ⟨0, 140, 147, false⟩
  | 8 => ⟨0, 0, 19, true⟩
  | 9 => ⟨0, 8, 19, false⟩
  | 10 => ⟨0, 129, 144, false⟩
  | 11 => ⟨0, 18, 34, false⟩
  | 12 => ⟨0, 131, 118, false⟩
  | 14 => ⟨0, 129, 130, false⟩
  | 15 => ⟨0, 158, 0, false⟩
  | 16 => ⟨0, 158, 15, true⟩
  | 17 => ⟨0, 0, 28, false⟩
  | 18 => ⟨0, 0, 0, true⟩
  | 19 => ⟨0, 129, 154, true⟩
  | 20 => ⟨0, 30, 56, false⟩
  | 21 => ⟨0, 30, 34, true⟩
  | 22 => ⟨0, 35, 123, true⟩
  | 24 => ⟨0, 57, 123, true⟩
  | 25 => ⟨0, 56, 148, true⟩
  | 26 => ⟨0, 148, 147, true⟩
  | 27 => ⟨0, 0, 146, true⟩
  | 28 => ⟨0, 27, 146, false⟩
  | 29 => ⟨0, 144, 118, false⟩
  | 30 => ⟨0, 0, 45, true⟩
  | 32 => ⟨0, 125, 0, false⟩
  | 33 => ⟨0, 18, 0, true⟩
  | 34 => ⟨0, 0, 112, false⟩
  | 35 => ⟨0, 0, 76, true⟩
  | 36 => ⟨0, 89, 0, true⟩
  | 37 => ⟨0, 51, 0, false⟩
  | 38 => ⟨0, 91, 37, true⟩
  | 39 => ⟨0, 51, 37, false⟩
  | 42 => ⟨0, 131, 76, false⟩
  | 44 => ⟨0, 129, 32, false⟩
  | 46 => ⟨0, 35, 76, true⟩
  | 47 => ⟨0, 81, 127, false⟩
  | 50 => ⟨0, 81, 76, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 174 174 := by
  apply W101Side28.packRows labels 50 86 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 174) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 50 \ labels) 118 118) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 86) (b := 58) labels (by decide) packing other

end Inventory26a7fbfbfefcf

namespace Inventory2efe79fffbbe6

def labels : Finset ℕ := {2, 3, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 50}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 39, 146, false⟩
  | 3 => ⟨0, 23, 43, false⟩
  | 6 => ⟨0, 138, 47, false⟩
  | 7 => ⟨0, 138, 53, true⟩
  | 8 => ⟨0, 23, 46, false⟩
  | 9 => ⟨0, 25, 120, true⟩
  | 10 => ⟨0, 13, 43, true⟩
  | 12 => ⟨0, 0, 42, false⟩
  | 13 => ⟨0, 0, 28, true⟩
  | 14 => ⟨0, 13, 28, true⟩
  | 16 => ⟨0, 25, 130, false⟩
  | 17 => ⟨0, 42, 130, true⟩
  | 18 => ⟨0, 59, 130, false⟩
  | 19 => ⟨0, 118, 42, false⟩
  | 20 => ⟨0, 117, 0, false⟩
  | 21 => ⟨0, 117, 20, true⟩
  | 22 => ⟨0, 128, 135, false⟩
  | 23 => ⟨0, 127, 87, false⟩
  | 24 => ⟨0, 127, 110, true⟩
  | 25 => ⟨0, 0, 120, true⟩
  | 26 => ⟨0, 118, 61, false⟩
  | 27 => ⟨0, 0, 0, true⟩
  | 28 => ⟨0, 158, 157, true⟩
  | 29 => ⟨0, 128, 157, false⟩
  | 32 => ⟨0, 0, 54, true⟩
  | 33 => ⟨0, 0, 87, false⟩
  | 34 => ⟨0, 151, 87, false⟩
  | 35 => ⟨0, 151, 121, true⟩
  | 38 => ⟨0, 39, 148, false⟩
  | 39 => ⟨0, 0, 146, true⟩
  | 40 => ⟨0, 145, 47, false⟩
  | 41 => ⟨0, 32, 46, false⟩
  | 42 => ⟨0, 74, 0, false⟩
  | 43 => ⟨0, 34, 87, false⟩
  | 44 => ⟨0, 74, 42, true⟩
  | 46 => ⟨0, 27, 0, false⟩
  | 47 => ⟨0, 138, 0, false⟩
  | 48 => ⟨0, 78, 87, false⟩
  | 50 => ⟨0, 78, 135, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 186 186 := by
  apply W101Side28.packRows labels 50 92 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 186) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 50 \ labels) 98 98) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 92) (b := 48) labels (by decide) packing other

end Inventory2efe79fffbbe6

namespace Inventory49ff7f5f3fff

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 47}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 32, 121, false⟩
  | 2 => ⟨0, 97, 135, true⟩
  | 3 => ⟨0, 28, 119, false⟩
  | 4 => ⟨0, 122, 41, true⟩
  | 5 => ⟨0, 28, 122, false⟩
  | 6 => ⟨0, 34, 43, true⟩
  | 7 => ⟨0, 21, 119, true⟩
  | 8 => ⟨0, 97, 37, true⟩
  | 9 => ⟨0, 95, 28, false⟩
  | 10 => ⟨0, 115, 124, true⟩
  | 11 => ⟨0, 21, 107, true⟩
  | 12 => ⟨0, 28, 30, true⟩
  | 13 => ⟨0, 0, 29, true⟩
  | 14 => ⟨0, 13, 29, false⟩
  | 17 => ⟨0, 105, 28, true⟩
  | 18 => ⟨0, 97, 116, true⟩
  | 19 => ⟨0, 40, 30, true⟩
  | 20 => ⟨0, 0, 107, false⟩
  | 21 => ⟨0, 76, 116, true⟩
  | 23 => ⟨0, 76, 138, true⟩
  | 25 => ⟨0, 34, 50, true⟩
  | 26 => ⟨0, 99, 135, true⟩
  | 27 => ⟨0, 95, 0, true⟩
  | 28 => ⟨0, 0, 0, true⟩
  | 29 => ⟨0, 97, 46, true⟩
  | 30 => ⟨0, 28, 0, false⟩
  | 31 => ⟨0, 0, 76, false⟩
  | 33 => ⟨0, 0, 43, false⟩
  | 34 => ⟨0, 0, 127, true⟩
  | 35 => ⟨0, 126, 41, false⟩
  | 36 => ⟨0, 59, 0, true⟩
  | 37 => ⟨0, 125, 124, true⟩
  | 38 => ⟨0, 59, 37, true⟩
  | 39 => ⟨0, 76, 76, true⟩
  | 40 => ⟨0, 122, 0, true⟩
  | 41 => ⟨0, 34, 121, false⟩
  | 44 => ⟨0, 32, 76, true⟩
  | 47 => ⟨0, 115, 76, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 162 162 := by
  apply W101Side28.packRows labels 47 80 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 162) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 50 \ labels) 134 134) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 80) (b := 66) labels (by decide) packing other

end Inventory49ff7f5f3fff

namespace Inventorya6efa7ddffff

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 30, 32, 33, 34, 35, 36, 38, 39, 40, 42, 43, 46, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 59, 22, true⟩
  | 2 => ⟨0, 123, 42, false⟩
  | 3 => ⟨0, 123, 38, true⟩
  | 4 => ⟨0, 141, 51, true⟩
  | 5 => ⟨0, 126, 38, true⟩
  | 6 => ⟨0, 27, 123, true⟩
  | 7 => ⟨0, 123, 44, false⟩
  | 8 => ⟨0, 115, 42, true⟩
  | 9 => ⟨0, 34, 24, false⟩
  | 10 => ⟨0, 121, 100, false⟩
  | 11 => ⟨0, 121, 110, true⟩
  | 12 => ⟨0, 109, 100, true⟩
  | 13 => ⟨0, 131, 38, false⟩
  | 14 => ⟨0, 148, 76, true⟩
  | 15 => ⟨0, 132, 76, false⟩
  | 16 => ⟨0, 44, 24, true⟩
  | 17 => ⟨0, 145, 38, true⟩
  | 19 => ⟨0, 60, 22, false⟩
  | 20 => ⟨0, 141, 56, false⟩
  | 21 => ⟨0, 59, 0, true⟩
  | 23 => ⟨0, 109, 76, true⟩
  | 24 => ⟨0, 34, 0, false⟩
  | 25 => ⟨0, 115, 51, false⟩
  | 26 => ⟨0, 0, 104, false⟩
  | 27 => ⟨0, 0, 76, true⟩
  | 30 => ⟨0, 132, 91, true⟩
  | 32 => ⟨0, 0, 130, false⟩
  | 33 => ⟨0, 0, 0, false⟩
  | 34 => ⟨0, 80, 42, false⟩
  | 35 => ⟨0, 44, 41, false⟩
  | 36 => ⟨0, 73, 76, true⟩
  | 38 => ⟨0, 123, 0, false⟩
  | 39 => ⟨0, 33, 123, false⟩
  | 40 => ⟨0, 121, 122, false⟩
  | 42 => ⟨0, 80, 0, false⟩
  | 43 => ⟨0, 0, 33, false⟩
  | 46 => ⟨0, 27, 76, true⟩
  | 48 => ⟨0, 73, 113, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 162 162 := by
  apply W101Side28.packRows labels 48 80 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 162) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 50 \ labels) 134 134) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 80) (b := 66) labels (by decide) packing other

end Inventorya6efa7ddffff

namespace Inventory3c47fdebfcff7

def labels : Finset ℕ := {1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 43, 47, 48, 49, 50}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 139, 112, true⟩
  | 2 => ⟨0, 18, 54, false⟩
  | 3 => ⟨0, 44, 47, true⟩
  | 5 => ⟨0, 129, 33, true⟩
  | 6 => ⟨0, 140, 147, true⟩
  | 7 => ⟨0, 36, 47, false⟩
  | 8 => ⟨0, 38, 29, false⟩
  | 9 => ⟨0, 129, 39, true⟩
  | 10 => ⟨0, 36, 37, false⟩
  | 11 => ⟨0, 100, 114, true⟩
  | 12 => ⟨0, 127, 142, false⟩
  | 15 => ⟨0, 96, 126, true⟩
  | 16 => ⟨0, 112, 33, false⟩
  | 17 => ⟨0, 18, 37, false⟩
  | 18 => ⟨0, 0, 37, true⟩
  | 19 => ⟨0, 127, 154, true⟩
  | 20 => ⟨0, 0, 56, false⟩
  | 21 => ⟨0, 47, 29, true⟩
  | 22 => ⟨0, 21, 54, false⟩
  | 24 => ⟨0, 44, 51, true⟩
  | 26 => ⟨0, 112, 49, true⟩
  | 27 => ⟨0, 146, 147, false⟩
  | 28 => ⟨0, 111, 114, false⟩
  | 29 => ⟨0, 38, 0, false⟩
  | 31 => ⟨0, 96, 142, true⟩
  | 32 => ⟨0, 102, 0, true⟩
  | 33 => ⟨0, 68, 0, false⟩
  | 34 => ⟨0, 140, 112, true⟩
  | 35 => ⟨0, 139, 76, true⟩
  | 36 => ⟨0, 138, 39, true⟩
  | 37 => ⟨0, 0, 0, false⟩
  | 38 => ⟨0, 100, 76, false⟩
  | 39 => ⟨0, 134, 0, false⟩
  | 43 => ⟨0, 68, 33, false⟩
  | 47 => ⟨0, 49, 126, true⟩
  | 48 => ⟨0, 0, 76, false⟩
  | 49 => ⟨0, 0, 124, true⟩
  | 50 => ⟨0, 49, 76, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 174 174 := by
  apply W101Side28.packRows labels 50 86 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 174) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 50 \ labels) 118 118) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 86) (b := 58) labels (by decide) packing other

end Inventory3c47fdebfcff7

namespace Inventory23edb5ffdffb9

def labels : Finset ℕ := {1, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 36, 37, 39, 40, 42, 43, 44, 45, 46, 50}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 24, 58, false⟩
  | 4 => ⟨0, 125, 29, true⟩
  | 5 => ⟨0, 132, 23, true⟩
  | 6 => ⟨0, 125, 23, false⟩
  | 8 => ⟨0, 129, 29, true⟩
  | 9 => ⟨0, 24, 34, true⟩
  | 10 => ⟨0, 27, 127, true⟩
  | 11 => ⟨0, 113, 23, false⟩
  | 12 => ⟨0, 26, 72, false⟩
  | 13 => ⟨0, 26, 58, true⟩
  | 14 => ⟨0, 24, 44, false⟩
  | 15 => ⟨0, 37, 158, true⟩
  | 16 => ⟨0, 52, 158, false⟩
  | 17 => ⟨0, 116, 128, false⟩
  | 19 => ⟨0, 155, 84, true⟩
  | 20 => ⟨0, 134, 84, false⟩
  | 21 => ⟨0, 112, 84, false⟩
  | 22 => ⟨0, 112, 105, true⟩
  | 23 => ⟨0, 113, 0, false⟩
  | 24 => ⟨0, 0, 34, true⟩
  | 25 => ⟨0, 0, 59, false⟩
  | 26 => ⟨0, 0, 112, false⟩
  | 27 => ⟨0, 0, 84, true⟩
  | 28 => ⟨0, 146, 145, true⟩
  | 29 => ⟨0, 116, 145, false⟩
  | 31 => ⟨0, 37, 127, false⟩
  | 33 => ⟨0, 0, 0, true⟩
  | 34 => ⟨0, 78, 0, false⟩
  | 36 => ⟨0, 0, 138, false⟩
  | 37 => ⟨0, 137, 0, true⟩
  | 39 => ⟨0, 39, 44, true⟩
  | 40 => ⟨0, 134, 104, true⟩
  | 42 => ⟨0, 27, 84, true⟩
  | 43 => ⟨0, 69, 84, true⟩
  | 44 => ⟨0, 33, 0, false⟩
  | 45 => ⟨0, 129, 38, true⟩
  | 46 => ⟨0, 69, 128, false⟩
  | 50 => ⟨0, 78, 34, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 174 174 := by
  apply W101Side28.packRows labels 50 86 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 174) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 50 \ labels) 118 118) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 86) (b := 58) labels (by decide) packing other

end Inventory23edb5ffdffb9

namespace Inventory7c4beb3bdffff

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 29, 30, 32, 34, 35, 36, 37, 38, 40, 43, 47, 48, 49, 50, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 137, 37, false⟩
  | 2 => ⟨0, 115, 53, false⟩
  | 3 => ⟨0, 128, 45, false⟩
  | 4 => ⟨0, 132, 51, false⟩
  | 5 => ⟨0, 132, 45, true⟩
  | 6 => ⟨0, 126, 48, true⟩
  | 7 => ⟨0, 118, 48, false⟩
  | 8 => ⟨0, 128, 37, false⟩
  | 9 => ⟨0, 93, 44, false⟩
  | 10 => ⟨0, 118, 37, true⟩
  | 11 => ⟨0, 135, 124, true⟩
  | 12 => ⟨0, 0, 64, false⟩
  | 13 => ⟨0, 0, 50, true⟩
  | 14 => ⟨0, 25, 36, false⟩
  | 15 => ⟨0, 103, 37, true⟩
  | 16 => ⟨0, 119, 124, true⟩
  | 17 => ⟨0, 101, 124, false⟩
  | 19 => ⟨0, 40, 57, false⟩
  | 20 => ⟨0, 40, 36, true⟩
  | 21 => ⟨0, 115, 55, false⟩
  | 22 => ⟨0, 93, 53, true⟩
  | 24 => ⟨0, 0, 26, false⟩
  | 25 => ⟨0, 0, 0, true⟩
  | 26 => ⟨0, 13, 50, false⟩
  | 29 => ⟨0, 146, 76, false⟩
  | 30 => ⟨0, 146, 105, true⟩
  | 32 => ⟨0, 60, 44, false⟩
  | 34 => ⟨0, 101, 141, true⟩
  | 35 => ⟨0, 25, 0, true⟩
  | 36 => ⟨0, 103, 0, true⟩
  | 37 => ⟨0, 139, 0, true⟩
  | 38 => ⟨0, 137, 38, false⟩
  | 40 => ⟨0, 135, 136, false⟩
  | 43 => ⟨0, 60, 0, true⟩
  | 47 => ⟨0, 99, 76, true⟩
  | 48 => ⟨0, 50, 76, false⟩
  | 49 => ⟨0, 0, 76, false⟩
  | 50 => ⟨0, 0, 125, true⟩
  | 51 => ⟨0, 50, 124, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 51 87 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 176) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 51 \ labels) 126 126) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 62) labels (by decide) packing other

end Inventory7c4beb3bdffff

namespace Inventory336fde37affff

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 25, 26, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 45, 46, 49, 50}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 31, 129, true⟩
  | 2 => ⟨0, 32, 129, false⟩
  | 3 => ⟨0, 105, 108, false⟩
  | 4 => ⟨0, 105, 103, true⟩
  | 5 => ⟨0, 77, 31, false⟩
  | 6 => ⟨0, 133, 31, true⟩
  | 7 => ⟨0, 31, 131, false⟩
  | 8 => ⟨0, 23, 129, true⟩
  | 9 => ⟨0, 109, 102, false⟩
  | 10 => ⟨0, 119, 114, false⟩
  | 11 => ⟨0, 119, 102, true⟩
  | 12 => ⟨0, 23, 116, true⟩
  | 13 => ⟨0, 105, 111, false⟩
  | 14 => ⟨0, 130, 127, true⟩
  | 15 => ⟨0, 144, 127, true⟩
  | 16 => ⟨0, 159, 127, false⟩
  | 18 => ⟨0, 111, 124, false⟩
  | 20 => ⟨0, 85, 103, true⟩
  | 21 => ⟨0, 109, 80, true⟩
  | 22 => ⟨0, 0, 116, false⟩
  | 23 => ⟨0, 85, 80, false⟩
  | 25 => ⟨0, 85, 151, false⟩
  | 26 => ⟨0, 85, 124, true⟩
  | 30 => ⟨0, 109, 0, true⟩
  | 31 => ⟨0, 77, 0, false⟩
  | 32 => ⟨0, 144, 143, true⟩
  | 33 => ⟨0, 111, 142, true⟩
  | 35 => ⟨0, 0, 80, true⟩
  | 36 => ⟨0, 40, 0, false⟩
  | 37 => ⟨0, 139, 0, true⟩
  | 38 => ⟨0, 0, 138, false⟩
  | 39 => ⟨0, 0, 0, false⟩
  | 40 => ⟨0, 0, 39, true⟩
  | 42 => ⟨0, 133, 38, false⟩
  | 43 => ⟨0, 40, 36, true⟩
  | 45 => ⟨0, 39, 131, false⟩
  | 46 => ⟨0, 130, 80, true⟩
  | 49 => ⟨0, 83, 31, false⟩
  | 50 => ⟨0, 35, 80, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 50 87 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 176) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 51 \ labels) 126 126) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 62) labels (by decide) packing other

end Inventory336fde37affff

namespace Inventory5ea4de7fff9ff

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 35, 36, 39, 42, 44, 46, 47, 48, 49, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 24, 27, false⟩
  | 2 => ⟨0, 24, 28, true⟩
  | 3 => ⟨0, 21, 27, true⟩
  | 4 => ⟨0, 149, 143, true⟩
  | 5 => ⟨0, 141, 64, true⟩
  | 6 => ⟨0, 146, 55, false⟩
  | 7 => ⟨0, 109, 143, false⟩
  | 8 => ⟨0, 146, 61, true⟩
  | 9 => ⟨0, 136, 55, false⟩
  | 12 => ⟨0, 141, 70, false⟩
  | 13 => ⟨0, 96, 118, true⟩
  | 14 => ⟨0, 122, 49, true⟩
  | 15 => ⟨0, 21, 31, true⟩
  | 16 => ⟨0, 136, 39, false⟩
  | 17 => ⟨0, 92, 132, true⟩
  | 18 => ⟨0, 122, 64, false⟩
  | 19 => ⟨0, 133, 124, false⟩
  | 20 => ⟨0, 0, 27, false⟩
  | 21 => ⟨0, 154, 61, false⟩
  | 22 => ⟨0, 153, 39, false⟩
  | 23 => ⟨0, 153, 124, true⟩
  | 24 => ⟨0, 109, 118, true⟩
  | 25 => ⟨0, 92, 150, true⟩
  | 26 => ⟨0, 0, 0, true⟩
  | 27 => ⟨0, 149, 148, true⟩
  | 30 => ⟨0, 58, 0, true⟩
  | 31 => ⟨0, 26, 0, false⟩
  | 32 => ⟨0, 117, 143, true⟩
  | 33 => ⟨0, 88, 49, false⟩
  | 35 => ⟨0, 0, 47, false⟩
  | 36 => ⟨0, 96, 82, false⟩
  | 39 => ⟨0, 136, 0, false⟩
  | 42 => ⟨0, 133, 82, false⟩
  | 44 => ⟨0, 47, 132, false⟩
  | 46 => ⟨0, 0, 82, false⟩
  | 47 => ⟨0, 0, 128, true⟩
  | 48 => ⟨0, 88, 0, true⟩
  | 49 => ⟨0, 47, 82, true⟩
  | 51 => ⟨0, 36, 31, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 51 87 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 176) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 51 \ labels) 126 126) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 62) labels (by decide) packing other

end Inventory5ea4de7fff9ff

namespace Inventory58edf3bfcefff

def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 33, 34, 35, 36, 37, 39, 40, 42, 43, 44, 48, 49, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 52, 132, true⟩
  | 2 => ⟨0, 151, 110, true⟩
  | 3 => ⟨0, 49, 129, false⟩
  | 4 => ⟨0, 149, 54, false⟩
  | 5 => ⟨0, 53, 129, false⟩
  | 6 => ⟨0, 52, 134, false⟩
  | 7 => ⟨0, 45, 132, true⟩
  | 8 => ⟨0, 15, 35, false⟩
  | 9 => ⟨0, 15, 25, true⟩
  | 10 => ⟨0, 49, 118, true⟩
  | 11 => ⟨0, 121, 113, false⟩
  | 12 => ⟨0, 15, 43, false⟩
  | 14 => ⟨0, 0, 41, false⟩
  | 15 => ⟨0, 0, 25, true⟩
  | 16 => ⟨0, 138, 37, true⟩
  | 19 => ⟨0, 118, 35, false⟩
  | 20 => ⟨0, 133, 113, true⟩
  | 21 => ⟨0, 154, 37, false⟩
  | 22 => ⟨0, 59, 118, false⟩
  | 23 => ⟨0, 153, 110, true⟩
  | 24 => ⟨0, 0, 0, true⟩
  | 25 => ⟨0, 151, 84, true⟩
  | 26 => ⟨0, 149, 58, false⟩
  | 28 => ⟨0, 0, 55, true⟩
  | 29 => ⟨0, 121, 84, false⟩
  | 30 => ⟨0, 118, 54, false⟩
  | 33 => ⟨0, 49, 84, true⟩
  | 34 => ⟨0, 104, 0, true⟩
  | 35 => ⟨0, 68, 0, false⟩
  | 36 => ⟨0, 45, 140, false⟩
  | 37 => ⟨0, 138, 0, false⟩
  | 39 => ⟨0, 82, 84, true⟩
  | 40 => ⟨0, 28, 43, true⟩
  | 42 => ⟨0, 133, 134, false⟩
  | 43 => ⟨0, 24, 0, false⟩
  | 44 => ⟨0, 0, 132, false⟩
  | 48 => ⟨0, 0, 84, false⟩
  | 49 => ⟨0, 68, 35, false⟩
  | 51 => ⟨0, 82, 124, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 51 87 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 176) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 51 \ labels) 126 126) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 62) labels (by decide) packing other

end Inventory58edf3bfcefff

namespace Inventory7af7fbed9f55f

def labels : Finset ℕ := {1, 2, 3, 4, 5, 7, 9, 11, 13, 14, 15, 16, 17, 20, 21, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 46, 48, 49, 50, 51}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 160, 30, true⟩
  | 2 => ⟨0, 40, 115, false⟩
  | 3 => ⟨0, 40, 111, true⟩
  | 4 => ⟨0, 42, 17, false⟩
  | 5 => ⟨0, 40, 144, true⟩
  | 7 => ⟨0, 128, 161, true⟩
  | 9 => ⟨0, 135, 119, false⟩
  | 11 => ⟨0, 47, 17, true⟩
  | 13 => ⟨0, 145, 115, false⟩
  | 14 => ⟨0, 146, 0, false⟩
  | 15 => ⟨0, 146, 14, true⟩
  | 16 => ⟨0, 42, 0, true⟩
  | 17 => ⟨0, 135, 151, true⟩
  | 20 => ⟨0, 22, 0, true⟩
  | 21 => ⟨0, 0, 0, false⟩
  | 23 => ⟨0, 135, 128, false⟩
  | 24 => ⟨0, 128, 169, true⟩
  | 26 => ⟨0, 40, 117, true⟩
  | 27 => ⟨0, 66, 117, false⟩
  | 28 => ⟨0, 58, 0, true⟩
  | 29 => ⟨0, 117, 0, true⟩
  | 30 => ⟨0, 86, 0, false⟩
  | 32 => ⟨0, 161, 0, false⟩
  | 33 => ⟨0, 94, 161, false⟩
  | 34 => ⟨0, 160, 32, true⟩
  | 35 => ⟨0, 159, 115, true⟩
  | 36 => ⟨0, 124, 30, true⟩
  | 37 => ⟨0, 86, 30, false⟩
  | 38 => ⟨0, 47, 29, false⟩
  | 39 => ⟨0, 0, 111, false⟩
  | 41 => ⟨0, 94, 119, true⟩
  | 42 => ⟨0, 152, 151, true⟩
  | 43 => ⟨0, 0, 67, true⟩
  | 44 => ⟨0, 0, 150, false⟩
  | 46 => ⟨0, 0, 21, false⟩
  | 48 => ⟨0, 145, 67, false⟩
  | 49 => ⟨0, 45, 144, true⟩
  | 50 => ⟨0, 43, 67, false⟩
  | 51 => ⟨0, 94, 67, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 194 194 := by
  apply W101Side28.packRows labels 51 96 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 194) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 51 \ labels) 96 96) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 96) (b := 47) labels (by decide) packing other

end Inventory7af7fbed9f55f

end W101.Staggered
