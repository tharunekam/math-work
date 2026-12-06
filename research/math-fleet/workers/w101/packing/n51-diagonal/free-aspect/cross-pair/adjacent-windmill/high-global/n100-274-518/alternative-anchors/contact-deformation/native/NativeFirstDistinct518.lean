module
public import W101Tables

@[expose] public section

/-! An explicit 518 by 518 square with 19 distinct oblong labels. -/
namespace W101.FirstDistinct518
open OblongCertificate W101Shelf OMA.S_mo_314229

def keys : List ℕ := [13, 14, 20, 32, 33, 43, 44, 54, 80, 81, 97, 102, 109, 122, 141, 142, 152, 252, 266]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 13 => ⟨0, 253, 224, false⟩
  | 14 => ⟨0, 253, 237, true⟩
  | 20 => ⟨0, 395, 81, true⟩
  | 32 => ⟨0, 311, 376, true⟩
  | 33 => ⟨0, 343, 376, false⟩
  | 43 => ⟨0, 267, 321, false⟩
  | 44 => ⟨0, 267, 364, true⟩
  | 54 => ⟨0, 311, 321, true⟩
  | 80 => ⟨0, 335, 0, true⟩
  | 81 => ⟨0, 253, 0, false⟩
  | 97 => ⟨0, 267, 224, false⟩
  | 102 => ⟨0, 415, 0, false⟩
  | 109 => ⟨0, 267, 409, false⟩
  | 122 => ⟨0, 395, 102, false⟩
  | 141 => ⟨0, 377, 376, true⟩
  | 142 => ⟨0, 253, 81, true⟩
  | 152 => ⟨0, 365, 224, false⟩
  | 252 => ⟨0, 0, 0, false⟩
  | 266 => ⟨0, 0, 252, false⟩
  | _ => ⟨0, 0, 0, false⟩

def bounded (k : ℕ) : Bool :=
  decide ((row k).x + wd k (row k).upright ≤ 518 ∧
    (row k).y + ht k (row k).upright ≤ 518)

def separate (k l : ℕ) : Bool :=
  decide (k = l ∨ (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y)

set_option maxRecDepth 20000 in
theorem bounds_checked : keys.all bounded = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem separation_checked : keys.all (fun k => keys.all (separate k)) = true := by decide +kernel

set_option maxRecDepth 20000 in
def packing : Packing labels 518 518 where
  x := fun k => (row k).x
  y := fun k => (row k).y
  r := fun k => (row k).upright
  bounds := by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp bounds_checked k (List.mem_toFinset.mp hk))
  sep := by
    intro k hk l hl hne
    have h := List.all_eq_true.mp separation_checked k (List.mem_toFinset.mp hk)
    have v := List.all_eq_true.mp h l (List.mem_toFinset.mp hl)
    unfold separate at v
    exact (of_decide_eq_true v).resolve_left hne
  area := by decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 518) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

#print axioms packing
#print axioms tiles

end W101.FirstDistinct518
