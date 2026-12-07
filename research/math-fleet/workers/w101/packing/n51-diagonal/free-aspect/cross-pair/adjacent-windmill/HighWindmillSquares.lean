import W101Tables

/-! Certified one-singleton windmill layouts with a square-area complement
at some raw prefix through 512. Coordinates originate in the independently
replayed table one-singleton-high-pilot.json (a9dfa7e8535e8e7fa943719ad740ad198d7377a7).
The finish theorems require a physical packing of the entire stated complement. -/

namespace W101.HighWindmill
open OblongCertificate W101Shelf OMA.S_mo_314229

namespace Inventory2000200031ae0a0a1
def labels : Finset ℕ := {1, 6, 8, 14, 16, 22, 23, 24, 26, 28, 29, 33, 34, 50, 66}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 58, 93, false⟩
  | 6 => ⟨0, 23, 96, true⟩
  | 8 => ⟨0, 29, 94, true⟩
  | 14 => ⟨0, 23, 103, true⟩
  | 16 => ⟨0, 67, 50, false⟩
  | 22 => ⟨0, 0, 96, false⟩
  | 23 => ⟨0, 37, 94, true⟩
  | 24 => ⟨0, 60, 93, true⟩
  | 26 => ⟨0, 58, 66, true⟩
  | 28 => ⟨0, 29, 66, false⟩
  | 29 => ⟨0, 0, 66, true⟩
  | 33 => ⟨0, 84, 50, false⟩
  | 34 => ⟨0, 84, 83, true⟩
  | 50 => ⟨0, 67, 0, false⟩
  | 66 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 118 118 := by
  apply W101Side28.packRows labels 66 58 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 118) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish100 (other : Packing (Finset.Icc 1 100 \ labels) 574 574) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 58) (b := 286) labels (by decide) packing other

end Inventory2000200031ae0a0a1

namespace Inventory2000200031760a097
def labels : Finset ℕ := {1, 2, 3, 5, 8, 14, 16, 22, 23, 25, 26, 27, 29, 33, 34, 50, 66}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 27, 95, true⟩
  | 2 => ⟨0, 57, 92, true⟩
  | 3 => ⟨0, 23, 94, false⟩
  | 5 => ⟨0, 23, 97, true⟩
  | 8 => ⟨0, 28, 95, false⟩
  | 14 => ⟨0, 23, 103, true⟩
  | 16 => ⟨0, 67, 50, false⟩
  | 22 => ⟨0, 37, 95, true⟩
  | 23 => ⟨0, 0, 94, true⟩
  | 25 => ⟨0, 59, 92, true⟩
  | 26 => ⟨0, 57, 66, false⟩
  | 27 => ⟨0, 0, 66, true⟩
  | 29 => ⟨0, 27, 66, false⟩
  | 33 => ⟨0, 84, 50, false⟩
  | 34 => ⟨0, 84, 83, true⟩
  | 50 => ⟨0, 67, 0, false⟩
  | 66 => ⟨0, 0, 0, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 118 118 := by
  apply W101Side28.packRows labels 66 58 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 118) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish100 (other : Packing (Finset.Icc 1 100 \ labels) 574 574) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 58) (b := 286) labels (by decide) packing other

end Inventory2000200031760a097

namespace Inventory20200000041021c6b33cbf
def labels : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 17, 18, 21, 22, 24, 26, 27, 31, 32, 33, 38, 45, 51, 78, 86}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 147, 24, true⟩
  | 2 => ⟨0, 144, 24, false⟩
  | 3 => ⟨0, 144, 21, false⟩
  | 4 => ⟨0, 109, 117, false⟩
  | 5 => ⟨0, 109, 111, true⟩
  | 6 => ⟨0, 111, 38, true⟩
  | 8 => ⟨0, 78, 70, true⟩
  | 11 => ⟨0, 109, 121, true⟩
  | 12 => ⟨0, 135, 26, false⟩
  | 13 => ⟨0, 86, 97, true⟩
  | 14 => ⟨0, 99, 97, false⟩
  | 17 => ⟨0, 148, 21, false⟩
  | 18 => ⟨0, 117, 26, true⟩
  | 21 => ⟨0, 144, 0, false⟩
  | 22 => ⟨0, 86, 111, false⟩
  | 24 => ⟨0, 111, 45, true⟩
  | 26 => ⟨0, 117, 0, false⟩
  | 27 => ⟨0, 86, 70, false⟩
  | 31 => ⟨0, 135, 38, true⟩
  | 32 => ⟨0, 78, 38, false⟩
  | 33 => ⟨0, 86, 133, false⟩
  | 38 => ⟨0, 78, 0, false⟩
  | 45 => ⟨0, 120, 121, false⟩
  | 51 => ⟨0, 114, 70, false⟩
  | 78 => ⟨0, 0, 0, true⟩
  | 86 => ⟨0, 0, 79, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 166 166 := by
  apply W101Side28.packRows labels 86 82 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 166) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish100 (other : Packing (Finset.Icc 1 100 \ labels) 562 562) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 82) (b := 280) labels (by decide) packing other

theorem finish291 (other : Packing (Finset.Icc 1 291 \ labels) 2876 2876) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 82) (b := 1437) labels (by decide) packing other

end Inventory20200000041021c6b33cbf

namespace Inventory4020000000022d78abe1ac
def labels : Finset ℕ := {3, 4, 6, 8, 9, 14, 15, 16, 17, 18, 20, 22, 24, 28, 29, 30, 31, 33, 35, 36, 38, 42, 78, 87}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 134, 131, true⟩
  | 4 => ⟨0, 113, 142, false⟩
  | 6 => ⟨0, 130, 107, false⟩
  | 8 => ⟨0, 128, 39, true⟩
  | 9 => ⟨0, 78, 70, false⟩
  | 14 => ⟨0, 113, 34, false⟩
  | 15 => ⟨0, 118, 131, false⟩
  | 16 => ⟨0, 111, 0, false⟩
  | 17 => ⟨0, 111, 16, true⟩
  | 18 => ⟨0, 118, 113, false⟩
  | 20 => ⟨0, 113, 146, false⟩
  | 22 => ⟨0, 113, 48, false⟩
  | 24 => ⟨0, 88, 142, false⟩
  | 28 => ⟨0, 137, 107, false⟩
  | 29 => ⟨0, 88, 113, false⟩
  | 30 => ⟨0, 136, 39, true⟩
  | 31 => ⟨0, 134, 135, false⟩
  | 33 => ⟨0, 78, 0, true⟩
  | 35 => ⟨0, 78, 34, true⟩
  | 36 => ⟨0, 130, 70, true⟩
  | 38 => ⟨0, 128, 0, true⟩
  | 42 => ⟨0, 88, 70, true⟩
  | 78 => ⟨0, 0, 0, true⟩
  | 87 => ⟨0, 0, 79, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 166 166 := by
  apply W101Side28.packRows labels 87 82 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 166) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish100 (other : Packing (Finset.Icc 1 100 \ labels) 562 562) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 82) (b := 280) labels (by decide) packing other

theorem finish291 (other : Packing (Finset.Icc 1 291 \ labels) 2876 2876) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 82) (b := 1437) labels (by decide) packing other

end Inventory4020000000022d78abe1ac

namespace Inventory20800000001b018c0823da0
def labels : Finset ℕ := {6, 8, 9, 11, 12, 13, 14, 18, 24, 31, 32, 36, 37, 45, 46, 48, 49, 84, 90}

private def row : ℕ → Entry 0
  | 6 => ⟨0, 84, 78, true⟩
  | 8 => ⟨0, 116, 0, false⟩
  | 9 => ⟨0, 116, 8, true⟩
  | 11 => ⟨0, 115, 115, true⟩
  | 12 => ⟨0, 115, 127, false⟩
  | 13 => ⟨0, 116, 18, false⟩
  | 14 => ⟨0, 130, 18, true⟩
  | 18 => ⟨0, 125, 0, false⟩
  | 24 => ⟨0, 90, 115, false⟩
  | 31 => ⟨0, 84, 0, false⟩
  | 32 => ⟨0, 144, 0, true⟩
  | 36 => ⟨0, 90, 78, true⟩
  | 37 => ⟨0, 90, 139, false⟩
  | 45 => ⟨0, 130, 33, false⟩
  | 46 => ⟨0, 84, 31, true⟩
  | 48 => ⟨0, 128, 127, true⟩
  | 49 => ⟨0, 126, 78, false⟩
  | 84 => ⟨0, 0, 0, true⟩
  | 90 => ⟨0, 0, 85, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 90 87 row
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

theorem finish120 (other : Packing (Finset.Icc 1 120 \ labels) 748 748) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 373) labels (by decide) packing other

theorem finish480 (other : Packing (Finset.Icc 1 480 \ labels) 6088 6088) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 3043) labels (by decide) packing other

end Inventory20800000001b018c0823da0

namespace Inventory410000000001c64a07c562e
def labels : Finset ℕ := {2, 3, 4, 6, 10, 11, 13, 15, 19, 20, 21, 22, 23, 30, 32, 35, 38, 39, 43, 44, 45, 85, 91}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 129, 31, false⟩
  | 3 => ⟨0, 137, 31, true⟩
  | 4 => ⟨0, 132, 31, false⟩
  | 6 => ⟨0, 86, 78, true⟩
  | 10 => ⟨0, 129, 21, false⟩
  | 11 => ⟨0, 118, 21, true⟩
  | 13 => ⟨0, 132, 123, true⟩
  | 15 => ⟨0, 130, 137, true⟩
  | 19 => ⟨0, 92, 117, true⟩
  | 20 => ⟨0, 111, 117, false⟩
  | 21 => ⟨0, 118, 0, false⟩
  | 22 => ⟨0, 130, 153, true⟩
  | 23 => ⟨0, 152, 153, false⟩
  | 30 => ⟨0, 145, 123, false⟩
  | 32 => ⟨0, 86, 0, true⟩
  | 35 => ⟨0, 140, 0, false⟩
  | 38 => ⟨0, 92, 137, true⟩
  | 39 => ⟨0, 92, 78, false⟩
  | 43 => ⟨0, 132, 35, false⟩
  | 44 => ⟨0, 132, 78, true⟩
  | 45 => ⟨0, 86, 33, false⟩
  | 85 => ⟨0, 0, 0, false⟩
  | 91 => ⟨0, 0, 85, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 91 87 row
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

theorem finish120 (other : Packing (Finset.Icc 1 120 \ labels) 748 748) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 373) labels (by decide) packing other

theorem finish480 (other : Packing (Finset.Icc 1 480 \ labels) 6088 6088) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 3043) labels (by decide) packing other

end Inventory410000000001c64a07c562e

namespace Inventory410000000001c64907ca62e
def labels : Finset ℕ := {2, 3, 4, 6, 10, 11, 14, 16, 19, 20, 21, 22, 23, 29, 32, 35, 38, 39, 43, 44, 45, 85, 91}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 129, 31, false⟩
  | 3 => ⟨0, 137, 31, true⟩
  | 4 => ⟨0, 132, 31, false⟩
  | 6 => ⟨0, 86, 78, true⟩
  | 10 => ⟨0, 129, 21, false⟩
  | 11 => ⟨0, 118, 21, true⟩
  | 14 => ⟨0, 132, 123, false⟩
  | 16 => ⟨0, 130, 137, false⟩
  | 19 => ⟨0, 92, 117, true⟩
  | 20 => ⟨0, 111, 117, false⟩
  | 21 => ⟨0, 118, 0, false⟩
  | 22 => ⟨0, 130, 153, true⟩
  | 23 => ⟨0, 152, 153, false⟩
  | 29 => ⟨0, 147, 123, true⟩
  | 32 => ⟨0, 86, 0, true⟩
  | 35 => ⟨0, 140, 0, false⟩
  | 38 => ⟨0, 92, 137, true⟩
  | 39 => ⟨0, 92, 78, false⟩
  | 43 => ⟨0, 132, 35, false⟩
  | 44 => ⟨0, 132, 78, true⟩
  | 45 => ⟨0, 86, 33, false⟩
  | 85 => ⟨0, 0, 0, false⟩
  | 91 => ⟨0, 0, 85, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 91 87 row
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

theorem finish120 (other : Packing (Finset.Icc 1 120 \ labels) 748 748) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 373) labels (by decide) packing other

theorem finish480 (other : Packing (Finset.Icc 1 480 \ labels) 6088 6088) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 3043) labels (by decide) packing other

end Inventory410000000001c64907ca62e

namespace Inventory4100000000208e8266c502f
def labels : Finset ℕ := {1, 2, 3, 4, 6, 13, 15, 19, 20, 22, 23, 26, 27, 30, 36, 38, 39, 40, 44, 50, 85, 91}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 125, 27, true⟩
  | 2 => ⟨0, 122, 27, false⟩
  | 3 => ⟨0, 122, 29, false⟩
  | 4 => ⟨0, 122, 32, true⟩
  | 6 => ⟨0, 86, 78, true⟩
  | 13 => ⟨0, 132, 123, true⟩
  | 15 => ⟨0, 130, 137, true⟩
  | 19 => ⟨0, 92, 117, true⟩
  | 20 => ⟨0, 111, 117, false⟩
  | 22 => ⟨0, 130, 153, true⟩
  | 23 => ⟨0, 152, 153, false⟩
  | 26 => ⟨0, 150, 0, true⟩
  | 27 => ⟨0, 122, 0, false⟩
  | 30 => ⟨0, 145, 123, false⟩
  | 36 => ⟨0, 86, 0, true⟩
  | 38 => ⟨0, 92, 137, true⟩
  | 39 => ⟨0, 92, 78, false⟩
  | 40 => ⟨0, 86, 37, true⟩
  | 44 => ⟨0, 132, 78, true⟩
  | 50 => ⟨0, 126, 27, true⟩
  | 85 => ⟨0, 0, 0, false⟩
  | 91 => ⟨0, 0, 85, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 91 87 row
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

theorem finish120 (other : Packing (Finset.Icc 1 120 \ labels) 748 748) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 373) labels (by decide) packing other

theorem finish480 (other : Packing (Finset.Icc 1 480 \ labels) 6088 6088) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 3043) labels (by decide) packing other

end Inventory4100000000208e8266c502f

namespace Inventory4100000000208e8166ca02f
def labels : Finset ℕ := {1, 2, 3, 4, 6, 14, 16, 19, 20, 22, 23, 26, 27, 29, 36, 38, 39, 40, 44, 50, 85, 91}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 125, 27, true⟩
  | 2 => ⟨0, 122, 27, false⟩
  | 3 => ⟨0, 122, 29, false⟩
  | 4 => ⟨0, 122, 32, true⟩
  | 6 => ⟨0, 86, 78, true⟩
  | 14 => ⟨0, 132, 123, false⟩
  | 16 => ⟨0, 130, 137, false⟩
  | 19 => ⟨0, 92, 117, true⟩
  | 20 => ⟨0, 111, 117, false⟩
  | 22 => ⟨0, 130, 153, true⟩
  | 23 => ⟨0, 152, 153, false⟩
  | 26 => ⟨0, 150, 0, true⟩
  | 27 => ⟨0, 122, 0, false⟩
  | 29 => ⟨0, 147, 123, true⟩
  | 36 => ⟨0, 86, 0, true⟩
  | 38 => ⟨0, 92, 137, true⟩
  | 39 => ⟨0, 92, 78, false⟩
  | 40 => ⟨0, 86, 37, true⟩
  | 44 => ⟨0, 132, 78, true⟩
  | 50 => ⟨0, 126, 27, true⟩
  | 85 => ⟨0, 0, 0, false⟩
  | 91 => ⟨0, 0, 85, false⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 91 87 row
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

theorem finish120 (other : Packing (Finset.Icc 1 120 \ labels) 748 748) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 373) labels (by decide) packing other

theorem finish480 (other : Packing (Finset.Icc 1 480 \ labels) 6088 6088) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 3043) labels (by decide) packing other

end Inventory4100000000208e8166ca02f

namespace Inventory21000000001c098803f492f
def labels : Finset ℕ := {1, 2, 3, 4, 6, 9, 12, 15, 17, 18, 19, 20, 21, 22, 32, 36, 37, 40, 47, 48, 49, 85, 90}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 135, 17, false⟩
  | 2 => ⟨0, 138, 129, true⟩
  | 3 => ⟨0, 140, 129, false⟩
  | 4 => ⟨0, 86, 80, true⟩
  | 6 => ⟨0, 138, 132, true⟩
  | 9 => ⟨0, 144, 129, true⟩
  | 12 => ⟨0, 140, 117, false⟩
  | 15 => ⟨0, 119, 17, false⟩
  | 17 => ⟨0, 119, 0, false⟩
  | 18 => ⟨0, 137, 0, false⟩
  | 19 => ⟨0, 156, 0, false⟩
  | 20 => ⟨0, 156, 19, true⟩
  | 21 => ⟨0, 135, 18, true⟩
  | 22 => ⟨0, 153, 117, false⟩
  | 32 => ⟨0, 86, 0, false⟩
  | 36 => ⟨0, 140, 80, true⟩
  | 37 => ⟨0, 138, 139, false⟩
  | 40 => ⟨0, 135, 40, false⟩
  | 47 => ⟨0, 90, 129, false⟩
  | 48 => ⟨0, 86, 32, false⟩
  | 49 => ⟨0, 90, 80, false⟩
  | 85 => ⟨0, 0, 0, false⟩
  | 90 => ⟨0, 0, 85, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 90 87 row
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

theorem finish120 (other : Packing (Finset.Icc 1 120 \ labels) 748 748) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 373) labels (by decide) packing other

theorem finish480 (other : Packing (Finset.Icc 1 480 \ labels) 6088 6088) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 3043) labels (by decide) packing other

end Inventory21000000001c098803f492f

namespace Inventory2100000000540380ca1ab2e
def labels : Finset ℕ := {2, 3, 4, 6, 9, 10, 12, 14, 16, 17, 22, 24, 27, 28, 36, 37, 38, 47, 49, 51, 85, 90}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 138, 129, true⟩
  | 3 => ⟨0, 140, 129, false⟩
  | 4 => ⟨0, 86, 80, true⟩
  | 6 => ⟨0, 138, 132, true⟩
  | 9 => ⟨0, 144, 129, true⟩
  | 10 => ⟨0, 142, 17, true⟩
  | 12 => ⟨0, 140, 117, false⟩
  | 14 => ⟨0, 137, 28, false⟩
  | 16 => ⟨0, 160, 0, true⟩
  | 17 => ⟨0, 142, 0, false⟩
  | 22 => ⟨0, 153, 117, false⟩
  | 24 => ⟨0, 152, 17, true⟩
  | 27 => ⟨0, 115, 0, true⟩
  | 28 => ⟨0, 86, 0, false⟩
  | 36 => ⟨0, 140, 80, true⟩
  | 37 => ⟨0, 138, 139, false⟩
  | 38 => ⟨0, 137, 42, false⟩
  | 47 => ⟨0, 90, 129, false⟩
  | 49 => ⟨0, 90, 80, false⟩
  | 51 => ⟨0, 86, 28, true⟩
  | 85 => ⟨0, 0, 0, false⟩
  | 90 => ⟨0, 0, 85, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 176 176 := by
  apply W101Side28.packRows labels 90 87 row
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

theorem finish120 (other : Packing (Finset.Icc 1 120 \ labels) 748 748) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 373) labels (by decide) packing other

theorem finish480 (other : Packing (Finset.Icc 1 480 \ labels) 6088 6088) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 87) (b := 3043) labels (by decide) packing other

end Inventory2100000000540380ca1ab2e

namespace Inventory10100000c1896301bc
def labels : Finset ℕ := {3, 4, 5, 6, 8, 9, 17, 18, 22, 23, 25, 28, 32, 33, 39, 40, 61, 69}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 61, 58, true⟩
  | 4 => ⟨0, 64, 58, false⟩
  | 5 => ⟨0, 92, 99, false⟩
  | 6 => ⟨0, 100, 18, true⟩
  | 8 => ⟨0, 97, 0, false⟩
  | 9 => ⟨0, 97, 8, true⟩
  | 17 => ⟨0, 80, 0, true⟩
  | 18 => ⟨0, 61, 0, false⟩
  | 22 => ⟨0, 69, 82, false⟩
  | 23 => ⟨0, 69, 58, true⟩
  | 25 => ⟨0, 106, 0, false⟩
  | 28 => ⟨0, 69, 104, false⟩
  | 32 => ⟨0, 100, 25, true⟩
  | 33 => ⟨0, 98, 99, false⟩
  | 39 => ⟨0, 61, 18, true⟩
  | 40 => ⟨0, 92, 58, true⟩
  | 61 => ⟨0, 0, 0, true⟩
  | 69 => ⟨0, 0, 62, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def packing : Packing labels 132 132 := by
  apply W101Side28.packRows labels 69 65 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 132) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish240 (other : Packing (Finset.Icc 1 240 \ labels) 2156 2156) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (a := 65) (b := 1077) labels (by decide) packing other

end Inventory10100000c1896301bc

#print axioms W101.HighWindmill.Inventory2000200031ae0a0a1.tiles
#print axioms W101.HighWindmill.Inventory2000200031ae0a0a1.finish100
#print axioms W101.HighWindmill.Inventory2000200031760a097.tiles
#print axioms W101.HighWindmill.Inventory2000200031760a097.finish100
#print axioms W101.HighWindmill.Inventory20200000041021c6b33cbf.tiles
#print axioms W101.HighWindmill.Inventory20200000041021c6b33cbf.finish100
#print axioms W101.HighWindmill.Inventory20200000041021c6b33cbf.finish291
#print axioms W101.HighWindmill.Inventory4020000000022d78abe1ac.tiles
#print axioms W101.HighWindmill.Inventory4020000000022d78abe1ac.finish100
#print axioms W101.HighWindmill.Inventory4020000000022d78abe1ac.finish291
#print axioms W101.HighWindmill.Inventory20800000001b018c0823da0.tiles
#print axioms W101.HighWindmill.Inventory20800000001b018c0823da0.finish120
#print axioms W101.HighWindmill.Inventory20800000001b018c0823da0.finish480
#print axioms W101.HighWindmill.Inventory410000000001c64a07c562e.tiles
#print axioms W101.HighWindmill.Inventory410000000001c64a07c562e.finish120
#print axioms W101.HighWindmill.Inventory410000000001c64a07c562e.finish480
#print axioms W101.HighWindmill.Inventory410000000001c64907ca62e.tiles
#print axioms W101.HighWindmill.Inventory410000000001c64907ca62e.finish120
#print axioms W101.HighWindmill.Inventory410000000001c64907ca62e.finish480
#print axioms W101.HighWindmill.Inventory4100000000208e8266c502f.tiles
#print axioms W101.HighWindmill.Inventory4100000000208e8266c502f.finish120
#print axioms W101.HighWindmill.Inventory4100000000208e8266c502f.finish480
#print axioms W101.HighWindmill.Inventory4100000000208e8166ca02f.tiles
#print axioms W101.HighWindmill.Inventory4100000000208e8166ca02f.finish120
#print axioms W101.HighWindmill.Inventory4100000000208e8166ca02f.finish480
#print axioms W101.HighWindmill.Inventory21000000001c098803f492f.tiles
#print axioms W101.HighWindmill.Inventory21000000001c098803f492f.finish120
#print axioms W101.HighWindmill.Inventory21000000001c098803f492f.finish480
#print axioms W101.HighWindmill.Inventory2100000000540380ca1ab2e.tiles
#print axioms W101.HighWindmill.Inventory2100000000540380ca1ab2e.finish120
#print axioms W101.HighWindmill.Inventory2100000000540380ca1ab2e.finish480
#print axioms W101.HighWindmill.Inventory10100000c1896301bc.tiles
#print axioms W101.HighWindmill.Inventory10100000c1896301bc.finish240

end W101.HighWindmill
