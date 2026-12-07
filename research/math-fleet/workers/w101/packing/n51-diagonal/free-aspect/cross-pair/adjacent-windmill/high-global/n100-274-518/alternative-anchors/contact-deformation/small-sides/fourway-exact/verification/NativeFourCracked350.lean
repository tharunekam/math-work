module
public import NativeSix350

@[expose] public section

/-! Four explicit 350-square inventories obtained by resolving one four-way junction. -/
namespace W101.FourCracked350
open OblongCertificate W101Shelf OMA.S_mo_314229

namespace Inventory1

def keys : List ℕ := [6, 7, 11, 12, 13, 18, 23, 26, 30, 31, 39, 41, 45, 46, 50, 61, 62, 65, 66, 73, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 6 => ⟨0, 261, 256, false⟩
  | 7 => ⟨0, 192, 256, true⟩
  | 11 => ⟨0, 61, 288, true⟩
  | 12 => ⟨0, 253, 96, false⟩
  | 13 => ⟨0, 98, 183, false⟩
  | 18 => ⟨0, 192, 90, false⟩
  | 23 => ⟨0, 187, 67, false⟩
  | 26 => ⟨0, 46, 261, true⟩
  | 30 => ⟨0, 199, 256, true⟩
  | 31 => ⟨0, 229, 256, false⟩
  | 39 => ⟨0, 72, 261, false⟩
  | 41 => ⟨0, 211, 67, false⟩
  | 45 => ⟨0, 0, 196, false⟩
  | 46 => ⟨0, 0, 241, true⟩
  | 50 => ⟨0, 61, 300, false⟩
  | 61 => ⟨0, 0, 288, true⟩
  | 62 => ⟨0, 199, 287, true⟩
  | 65 => ⟨0, 46, 196, false⟩
  | 66 => ⟨0, 187, 0, true⟩
  | 73 => ⟨0, 192, 108, false⟩
  | 75 => ⟨0, 192, 181, false⟩
  | 80 => ⟨0, 112, 183, true⟩
  | 81 => ⟨0, 268, 181, false⟩
  | 84 => ⟨0, 266, 96, true⟩
  | 86 => ⟨0, 112, 264, false⟩
  | 88 => ⟨0, 261, 262, false⟩
  | 89 => ⟨0, 98, 0, true⟩
  | 93 => ⟨0, 98, 90, false⟩
  | 96 => ⟨0, 253, 0, false⟩
  | 97 => ⟨0, 0, 0, false⟩
  | 98 => ⟨0, 0, 97, true⟩
  | _ => ⟨0, 0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 350 350 :=
  W101.Six350.ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 350) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem finish (other : Packing (Finset.Icc 1 100 \ labels) 470 470) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (N := 100) (a := 174) (b := 234) labels (by decide +kernel) packing other

#print axioms packing
#print axioms tiles
#print axioms finish
end Inventory1

namespace Inventory2

def keys : List ℕ := [6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 41, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 85, 86, 88, 89, 93, 96, 97, 98]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 6 => ⟨0, 261, 256, false⟩
  | 7 => ⟨0, 192, 256, true⟩
  | 11 => ⟨0, 253, 96, true⟩
  | 12 => ⟨0, 61, 288, false⟩
  | 13 => ⟨0, 98, 183, false⟩
  | 18 => ⟨0, 192, 90, false⟩
  | 23 => ⟨0, 187, 67, false⟩
  | 27 => ⟨0, 46, 261, false⟩
  | 30 => ⟨0, 199, 256, true⟩
  | 31 => ⟨0, 229, 256, false⟩
  | 38 => ⟨0, 74, 261, true⟩
  | 41 => ⟨0, 211, 67, false⟩
  | 45 => ⟨0, 0, 196, false⟩
  | 46 => ⟨0, 0, 241, true⟩
  | 50 => ⟨0, 61, 300, false⟩
  | 61 => ⟨0, 0, 288, true⟩
  | 62 => ⟨0, 199, 287, true⟩
  | 65 => ⟨0, 46, 196, false⟩
  | 66 => ⟨0, 187, 0, true⟩
  | 72 => ⟨0, 192, 108, true⟩
  | 75 => ⟨0, 192, 181, false⟩
  | 80 => ⟨0, 112, 183, true⟩
  | 81 => ⟨0, 268, 181, false⟩
  | 85 => ⟨0, 264, 96, false⟩
  | 86 => ⟨0, 112, 264, false⟩
  | 88 => ⟨0, 261, 262, false⟩
  | 89 => ⟨0, 98, 0, true⟩
  | 93 => ⟨0, 98, 90, false⟩
  | 96 => ⟨0, 253, 0, false⟩
  | 97 => ⟨0, 0, 0, false⟩
  | 98 => ⟨0, 0, 97, true⟩
  | _ => ⟨0, 0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 350 350 :=
  W101.Six350.ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 350) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem finish (other : Packing (Finset.Icc 1 100 \ labels) 470 470) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (N := 100) (a := 174) (b := 234) labels (by decide +kernel) packing other

#print axioms packing
#print axioms tiles
#print axioms finish
end Inventory2

namespace Inventory3

def keys : List ℕ := [6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 6 => ⟨0, 261, 256, false⟩
  | 7 => ⟨0, 192, 256, true⟩
  | 11 => ⟨0, 254, 97, true⟩
  | 12 => ⟨0, 61, 288, false⟩
  | 13 => ⟨0, 98, 183, false⟩
  | 18 => ⟨0, 192, 90, true⟩
  | 23 => ⟨0, 187, 66, true⟩
  | 27 => ⟨0, 46, 261, false⟩
  | 30 => ⟨0, 199, 256, true⟩
  | 31 => ⟨0, 229, 256, false⟩
  | 38 => ⟨0, 74, 261, true⟩
  | 43 => ⟨0, 210, 66, false⟩
  | 45 => ⟨0, 0, 196, false⟩
  | 46 => ⟨0, 0, 241, true⟩
  | 50 => ⟨0, 61, 300, false⟩
  | 61 => ⟨0, 0, 288, true⟩
  | 62 => ⟨0, 199, 287, true⟩
  | 65 => ⟨0, 46, 196, false⟩
  | 66 => ⟨0, 187, 0, false⟩
  | 72 => ⟨0, 192, 109, false⟩
  | 75 => ⟨0, 192, 181, false⟩
  | 80 => ⟨0, 112, 183, true⟩
  | 81 => ⟨0, 268, 181, false⟩
  | 84 => ⟨0, 265, 97, false⟩
  | 86 => ⟨0, 112, 264, false⟩
  | 88 => ⟨0, 261, 262, false⟩
  | 89 => ⟨0, 98, 0, true⟩
  | 93 => ⟨0, 98, 90, false⟩
  | 96 => ⟨0, 254, 0, true⟩
  | 97 => ⟨0, 0, 0, false⟩
  | 98 => ⟨0, 0, 97, true⟩
  | _ => ⟨0, 0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 350 350 :=
  W101.Six350.ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 350) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem finish (other : Packing (Finset.Icc 1 100 \ labels) 470 470) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (N := 100) (a := 174) (b := 234) labels (by decide +kernel) packing other

#print axioms packing
#print axioms tiles
#print axioms finish
end Inventory3

namespace Inventory4

def keys : List ℕ := [6, 7, 11, 12, 13, 19, 24, 27, 30, 31, 38, 42, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 6 => ⟨0, 261, 256, false⟩
  | 7 => ⟨0, 192, 256, true⟩
  | 11 => ⟨0, 254, 97, true⟩
  | 12 => ⟨0, 61, 288, false⟩
  | 13 => ⟨0, 98, 183, false⟩
  | 19 => ⟨0, 192, 90, false⟩
  | 24 => ⟨0, 187, 66, false⟩
  | 27 => ⟨0, 46, 261, false⟩
  | 30 => ⟨0, 199, 256, true⟩
  | 31 => ⟨0, 229, 256, false⟩
  | 38 => ⟨0, 74, 261, true⟩
  | 42 => ⟨0, 212, 66, true⟩
  | 45 => ⟨0, 0, 196, false⟩
  | 46 => ⟨0, 0, 241, true⟩
  | 50 => ⟨0, 61, 300, false⟩
  | 61 => ⟨0, 0, 288, true⟩
  | 62 => ⟨0, 199, 287, true⟩
  | 65 => ⟨0, 46, 196, false⟩
  | 66 => ⟨0, 187, 0, false⟩
  | 72 => ⟨0, 192, 109, false⟩
  | 75 => ⟨0, 192, 181, false⟩
  | 80 => ⟨0, 112, 183, true⟩
  | 81 => ⟨0, 268, 181, false⟩
  | 84 => ⟨0, 265, 97, false⟩
  | 86 => ⟨0, 112, 264, false⟩
  | 88 => ⟨0, 261, 262, false⟩
  | 89 => ⟨0, 98, 0, true⟩
  | 93 => ⟨0, 98, 90, false⟩
  | 96 => ⟨0, 254, 0, true⟩
  | 97 => ⟨0, 0, 0, false⟩
  | 98 => ⟨0, 0, 97, true⟩
  | _ => ⟨0, 0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 350 350 :=
  W101.Six350.ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 350) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem finish (other : Packing (Finset.Icc 1 100 \ labels) 470 470) :
    OMA.R_mo_314229_R1.H2 :=
  W101Side28.combine (N := 100) (a := 174) (b := 234) labels (by decide +kernel) packing other

#print axioms packing
#print axioms tiles
#print axioms finish
end Inventory4

end W101.FourCracked350
