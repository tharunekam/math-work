module
public import W101Tables
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace OMA.R_mo_314229_R1
open OMA.S_mo_314229
def H2 : Prop :=
  ∃ (N g : ℕ) (f : ℕ → Fin (g+2)) (t : Fin (g+2) → ℕ)
    (x y : ℕ → ℕ) (r : ℕ → Bool),
    let side := fun i => 2 * (t i + 1)
    (∀ i, (∑ k ∈ (Finset.Icc 1 N).filter (fun k => f k = i), k*(k+1)) = side i * side i) ∧
    (∀ k ∈ Finset.Icc 1 N, x k + wd k (r k) ≤ side (f k) ∧ y k + ht k (r k) ≤ side (f k)) ∧
    (∀ k ∈ Finset.Icc 1 N, ∀ l ∈ Finset.Icc 1 N, k ≠ l → f k = f l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)


end OMA.R_mo_314229_R1
namespace W101Side28
open OblongCertificate W101Shelf OMA.S_mo_314229
theorem combine {N a b : ℕ} (A : Finset ℕ) (sub : A ⊆ Finset.Icc 1 N)
    (first : Packing A (2*(a+1)) (2*(a+1)))
    (second : Packing (Finset.Icc 1 N \ A) (2*(b+1)) (2*(b+1))) :
    OMA.R_mo_314229_R1.H2 := by
  let f (k : ℕ) : Fin 2 := if k ∈ A then 0 else 1
  let t (i : Fin 2) : ℕ := if i = 0 then a else b
  let x (k : ℕ) := if k ∈ A then first.x k else second.x k
  let y (k : ℕ) := if k ∈ A then first.y k else second.y k
  let r (k : ℕ) := if k ∈ A then first.r k else second.r k
  have g0 : (Finset.Icc 1 N).filter (fun k => f k = 0) = A := by
    ext k
    by_cases h : k ∈ A
    · simp [f, h, sub h]
    · simp [f, h]
  have g1 : (Finset.Icc 1 N).filter (fun k => f k = 1) = Finset.Icc 1 N \ A := by
    ext k
    by_cases h : k ∈ A <;> simp [f, h]
  refine ⟨N, 0, f, t, x, y, r, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (∑ k ∈ (Finset.Icc 1 N).filter (fun k => f k = 0), k*(k+1)) = _
      rw [g0]
      exact first.area
    · change (∑ k ∈ (Finset.Icc 1 N).filter (fun k => f k = 1), k*(k+1)) = _
      rw [g1]
      exact second.area
  · intro k hk
    by_cases h : k ∈ A
    · simpa [x, y, r, t, f, h] using first.bounds k h
    · simpa [x, y, r, t, f, h] using second.bounds k (Finset.mem_sdiff.mpr ⟨hk, h⟩)
  · intro k hk l hl different same
    by_cases ka : k ∈ A <;> by_cases la : l ∈ A
    · simpa [x, y, r, ka, la] using first.sep k ka l la different
    · simp [f, ka, la] at same
    · simp [f, ka, la] at same
    · simpa [x, y, r, ka, la] using second.sep k (Finset.mem_sdiff.mpr ⟨hk, ka⟩)
        l (Finset.mem_sdiff.mpr ⟨hl, la⟩) different


end W101Side28

/-! Six different tilings of the 350-square inside the first hundred oblongs.
Each gives the registered finite coordinate witness once its exact 470-square
complement is packed. Coordinates are from the reconstructed Jandhyala panels
and the independently recovered 178 by 179 replacement. -/
namespace W101.Six350
open OblongCertificate W101Shelf OMA.S_mo_314229

def bounded (row : ℕ → Entry 0) (k : ℕ) : Bool :=
  decide ((row k).x + wd k (row k).upright ≤ 350 ∧
    (row k).y + ht k (row k).upright ≤ 350)

def separate (row : ℕ → Entry 0) (k l : ℕ) : Bool :=
  decide (k = l ∨ (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y)

def ofRows (keys : List ℕ) (row : ℕ → Entry 0)
    (hb : keys.all (bounded row) = true)
    (hs : keys.all (fun k => keys.all (separate row k)) = true)
    (ha : (∑ k ∈ keys.toFinset, k * (k + 1)) = 350 * 350) :
    Packing keys.toFinset 350 350 where
  x := fun k => (row k).x
  y := fun k => (row k).y
  r := fun k => (row k).upright
  bounds := by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp hb k (List.mem_toFinset.mp hk))
  sep := by
    intro k hk l hl hne
    have h := List.all_eq_true.mp hs k (List.mem_toFinset.mp hk)
    have v := List.all_eq_true.mp h l (List.mem_toFinset.mp hl)
    unfold separate at v
    exact (of_decide_eq_true v).resolve_left hne
  area := ha

namespace Inventory1

def keys : List ℕ := [1, 2, 3, 5, 7, 9, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 27, 30, 31, 32, 33, 34, 35, 39, 40, 41, 44, 45, 47, 49, 50, 55, 61, 73, 75, 77, 79, 82, 85, 86, 89, 91, 93, 94, 95]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 1 => ⟨0, 303, 226, true⟩
  | 2 => ⟨0, 90, 261, true⟩
  | 3 => ⟨0, 281, 252, true⟩
  | 5 => ⟨0, 137, 220, false⟩
  | 7 => ⟨0, 164, 170, true⟩
  | 9 => ⟨0, 105, 24, false⟩
  | 12 => ⟨0, 253, 95, true⟩
  | 13 => ⟨0, 164, 178, true⟩
  | 14 => ⟨0, 270, 256, true⟩
  | 15 => ⟨0, 115, 24, true⟩
  | 19 => ⟨0, 284, 252, false⟩
  | 20 => ⟨0, 95, 74, true⟩
  | 21 => ⟨0, 143, 170, true⟩
  | 22 => ⟨0, 265, 86, false⟩
  | 23 => ⟨0, 281, 228, true⟩
  | 24 => ⟨0, 105, 0, false⟩
  | 27 => ⟨0, 254, 228, true⟩
  | 30 => ⟨0, 320, 147, true⟩
  | 31 => ⟨0, 288, 147, false⟩
  | 32 => ⟨0, 73, 0, true⟩
  | 33 => ⟨0, 143, 192, false⟩
  | 34 => ⟨0, 253, 144, false⟩
  | 35 => ⟨0, 253, 108, true⟩
  | 39 => ⟨0, 137, 225, false⟩
  | 40 => ⟨0, 130, 0, false⟩
  | 41 => ⟨0, 73, 33, false⟩
  | 44 => ⟨0, 92, 220, false⟩
  | 45 => ⟨0, 304, 226, false⟩
  | 47 => ⟨0, 303, 178, true⟩
  | 49 => ⟨0, 254, 178, true⟩
  | 50 => ⟨0, 92, 170, false⟩
  | 55 => ⟨0, 115, 40, false⟩
  | 61 => ⟨0, 288, 86, false⟩
  | 73 => ⟨0, 0, 0, true⟩
  | 75 => ⟨0, 95, 95, false⟩
  | 77 => ⟨0, 177, 178, true⟩
  | 79 => ⟨0, 270, 271, false⟩
  | 82 => ⟨0, 171, 95, true⟩
  | 85 => ⟨0, 265, 0, true⟩
  | 86 => ⟨0, 90, 264, false⟩
  | 89 => ⟨0, 0, 261, false⟩
  | 91 => ⟨0, 0, 170, false⟩
  | 93 => ⟨0, 177, 256, true⟩
  | 94 => ⟨0, 171, 0, true⟩
  | 95 => ⟨0, 0, 74, true⟩
  | _ => ⟨0, 0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 350 350 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

def keys : List ℕ := [1, 2, 4, 5, 7, 9, 12, 13, 14, 15, 18, 20, 21, 22, 23, 24, 27, 30, 31, 32, 33, 34, 35, 39, 40, 41, 44, 45, 46, 48, 50, 55, 61, 74, 75, 76, 78, 82, 85, 86, 89, 91, 93, 94, 97]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 1 => ⟨0, 124, 46, true⟩
  | 2 => ⟨0, 90, 261, true⟩
  | 4 => ⟨0, 102, 72, false⟩
  | 5 => ⟨0, 137, 220, false⟩
  | 7 => ⟨0, 164, 170, true⟩
  | 9 => ⟨0, 284, 202, false⟩
  | 12 => ⟨0, 253, 95, true⟩
  | 13 => ⟨0, 164, 178, true⟩
  | 14 => ⟨0, 93, 76, true⟩
  | 15 => ⟨0, 294, 202, true⟩
  | 18 => ⟨0, 107, 72, true⟩
  | 20 => ⟨0, 274, 252, true⟩
  | 21 => ⟨0, 143, 170, true⟩
  | 22 => ⟨0, 265, 86, false⟩
  | 23 => ⟨0, 102, 48, true⟩
  | 24 => ⟨0, 284, 178, false⟩
  | 27 => ⟨0, 75, 48, true⟩
  | 30 => ⟨0, 320, 147, true⟩
  | 31 => ⟨0, 288, 147, false⟩
  | 32 => ⟨0, 252, 178, true⟩
  | 33 => ⟨0, 143, 192, false⟩
  | 34 => ⟨0, 253, 144, false⟩
  | 35 => ⟨0, 253, 108, true⟩
  | 39 => ⟨0, 137, 225, false⟩
  | 40 => ⟨0, 309, 178, false⟩
  | 41 => ⟨0, 252, 211, false⟩
  | 44 => ⟨0, 92, 220, false⟩
  | 45 => ⟨0, 125, 46, false⟩
  | 46 => ⟨0, 124, 0, false⟩
  | 48 => ⟨0, 75, 0, false⟩
  | 50 => ⟨0, 92, 170, false⟩
  | 55 => ⟨0, 294, 218, false⟩
  | 61 => ⟨0, 288, 86, false⟩
  | 74 => ⟨0, 177, 178, false⟩
  | 75 => ⟨0, 0, 0, true⟩
  | 76 => ⟨0, 274, 273, true⟩
  | 78 => ⟨0, 93, 91, true⟩
  | 82 => ⟨0, 171, 95, true⟩
  | 85 => ⟨0, 265, 0, true⟩
  | 86 => ⟨0, 90, 264, false⟩
  | 89 => ⟨0, 0, 261, false⟩
  | 91 => ⟨0, 0, 170, false⟩
  | 93 => ⟨0, 0, 76, true⟩
  | 94 => ⟨0, 171, 0, true⟩
  | 97 => ⟨0, 177, 252, true⟩
  | _ => ⟨0, 0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 350 350 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

def keys : List ℕ := [2, 3, 4, 5, 7, 9, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 28, 30, 31, 32, 33, 34, 35, 39, 40, 41, 43, 44, 47, 50, 53, 55, 61, 70, 73, 74, 76, 82, 85, 86, 89, 91, 94, 97, 98]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 2 => ⟨0, 90, 261, true⟩
  | 3 => ⟨0, 94, 68, false⟩
  | 4 => ⟨0, 113, 48, true⟩
  | 5 => ⟨0, 137, 220, false⟩
  | 7 => ⟨0, 164, 170, true⟩
  | 9 => ⟨0, 284, 202, false⟩
  | 12 => ⟨0, 253, 95, true⟩
  | 13 => ⟨0, 164, 178, true⟩
  | 14 => ⟨0, 113, 53, true⟩
  | 15 => ⟨0, 294, 202, true⟩
  | 19 => ⟨0, 94, 48, true⟩
  | 20 => ⟨0, 274, 252, true⟩
  | 21 => ⟨0, 143, 170, true⟩
  | 22 => ⟨0, 265, 86, false⟩
  | 23 => ⟨0, 70, 48, false⟩
  | 24 => ⟨0, 284, 178, false⟩
  | 28 => ⟨0, 98, 68, false⟩
  | 30 => ⟨0, 320, 147, true⟩
  | 31 => ⟨0, 288, 147, false⟩
  | 32 => ⟨0, 252, 178, true⟩
  | 33 => ⟨0, 143, 192, false⟩
  | 34 => ⟨0, 253, 144, false⟩
  | 35 => ⟨0, 253, 108, true⟩
  | 39 => ⟨0, 137, 225, false⟩
  | 40 => ⟨0, 309, 178, false⟩
  | 41 => ⟨0, 252, 211, false⟩
  | 43 => ⟨0, 127, 53, false⟩
  | 44 => ⟨0, 92, 220, false⟩
  | 47 => ⟨0, 70, 0, true⟩
  | 50 => ⟨0, 92, 170, false⟩
  | 53 => ⟨0, 117, 0, false⟩
  | 55 => ⟨0, 294, 218, false⟩
  | 61 => ⟨0, 288, 86, false⟩
  | 70 => ⟨0, 0, 0, true⟩
  | 73 => ⟨0, 98, 96, true⟩
  | 74 => ⟨0, 177, 178, false⟩
  | 76 => ⟨0, 274, 273, true⟩
  | 82 => ⟨0, 171, 95, true⟩
  | 85 => ⟨0, 265, 0, true⟩
  | 86 => ⟨0, 90, 264, false⟩
  | 89 => ⟨0, 0, 261, false⟩
  | 91 => ⟨0, 0, 170, false⟩
  | 94 => ⟨0, 171, 0, true⟩
  | 97 => ⟨0, 177, 252, true⟩
  | 98 => ⟨0, 0, 71, true⟩
  | _ => ⟨0, 0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 350 350 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

def keys : List ℕ := [2, 3, 4, 5, 7, 9, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 29, 30, 31, 32, 33, 34, 35, 39, 40, 41, 43, 44, 46, 50, 52, 55, 61, 71, 73, 74, 76, 82, 85, 86, 89, 91, 94, 97, 98]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 2 => ⟨0, 90, 261, true⟩
  | 3 => ⟨0, 95, 67, true⟩
  | 4 => ⟨0, 114, 47, true⟩
  | 5 => ⟨0, 137, 220, false⟩
  | 7 => ⟨0, 164, 170, true⟩
  | 9 => ⟨0, 284, 202, false⟩
  | 12 => ⟨0, 253, 95, true⟩
  | 13 => ⟨0, 164, 178, true⟩
  | 14 => ⟨0, 114, 52, true⟩
  | 15 => ⟨0, 294, 202, true⟩
  | 19 => ⟨0, 95, 47, true⟩
  | 20 => ⟨0, 274, 252, true⟩
  | 21 => ⟨0, 143, 170, true⟩
  | 22 => ⟨0, 265, 86, false⟩
  | 23 => ⟨0, 72, 47, true⟩
  | 24 => ⟨0, 284, 178, false⟩
  | 29 => ⟨0, 98, 67, false⟩
  | 30 => ⟨0, 320, 147, true⟩
  | 31 => ⟨0, 288, 147, false⟩
  | 32 => ⟨0, 252, 178, true⟩
  | 33 => ⟨0, 143, 192, false⟩
  | 34 => ⟨0, 253, 144, false⟩
  | 35 => ⟨0, 253, 108, true⟩
  | 39 => ⟨0, 137, 225, false⟩
  | 40 => ⟨0, 309, 178, false⟩
  | 41 => ⟨0, 252, 211, false⟩
  | 43 => ⟨0, 128, 52, true⟩
  | 44 => ⟨0, 92, 220, false⟩
  | 46 => ⟨0, 72, 0, true⟩
  | 50 => ⟨0, 92, 170, false⟩
  | 52 => ⟨0, 118, 0, false⟩
  | 55 => ⟨0, 294, 218, false⟩
  | 61 => ⟨0, 288, 86, false⟩
  | 71 => ⟨0, 0, 0, false⟩
  | 73 => ⟨0, 98, 96, true⟩
  | 74 => ⟨0, 177, 178, false⟩
  | 76 => ⟨0, 274, 273, true⟩
  | 82 => ⟨0, 171, 95, true⟩
  | 85 => ⟨0, 265, 0, true⟩
  | 86 => ⟨0, 90, 264, false⟩
  | 89 => ⟨0, 0, 261, false⟩
  | 91 => ⟨0, 0, 170, false⟩
  | 94 => ⟨0, 171, 0, true⟩
  | 97 => ⟨0, 177, 252, true⟩
  | 98 => ⟨0, 0, 71, true⟩
  | _ => ⟨0, 0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 350 350 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

namespace Inventory5

def keys : List ℕ := [1, 2, 3, 4, 5, 7, 9, 12, 13, 14, 16, 19, 20, 21, 22, 23, 24, 26, 28, 30, 33, 34, 39, 41, 42, 43, 44, 45, 46, 47, 48, 50, 54, 57, 70, 72, 76, 77, 78, 79, 86, 89, 91, 94, 98, 100]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 1 => ⟨0, 302, 225, false⟩
  | 2 => ⟨0, 90, 261, true⟩
  | 3 => ⟨0, 94, 68, false⟩
  | 4 => ⟨0, 281, 250, true⟩
  | 5 => ⟨0, 137, 220, false⟩
  | 7 => ⟨0, 164, 170, true⟩
  | 9 => ⟨0, 282, 26, false⟩
  | 12 => ⟨0, 117, 55, true⟩
  | 13 => ⟨0, 164, 178, true⟩
  | 14 => ⟨0, 271, 255, true⟩
  | 16 => ⟨0, 292, 26, false⟩
  | 19 => ⟨0, 285, 250, true⟩
  | 20 => ⟨0, 272, 78, true⟩
  | 21 => ⟨0, 143, 170, true⟩
  | 22 => ⟨0, 94, 46, false⟩
  | 23 => ⟨0, 281, 226, true⟩
  | 24 => ⟨0, 70, 46, true⟩
  | 26 => ⟨0, 282, 0, false⟩
  | 28 => ⟨0, 253, 226, true⟩
  | 30 => ⟨0, 98, 68, false⟩
  | 33 => ⟨0, 143, 192, false⟩
  | 34 => ⟨0, 248, 0, true⟩
  | 39 => ⟨0, 137, 225, false⟩
  | 41 => ⟨0, 309, 0, true⟩
  | 42 => ⟨0, 129, 55, true⟩
  | 43 => ⟨0, 248, 35, false⟩
  | 44 => ⟨0, 92, 220, false⟩
  | 45 => ⟨0, 304, 225, false⟩
  | 46 => ⟨0, 70, 0, false⟩
  | 47 => ⟨0, 302, 178, false⟩
  | 48 => ⟨0, 253, 178, false⟩
  | 50 => ⟨0, 92, 170, false⟩
  | 54 => ⟨0, 117, 0, true⟩
  | 57 => ⟨0, 292, 42, false⟩
  | 70 => ⟨0, 0, 0, true⟩
  | 72 => ⟨0, 98, 98, false⟩
  | 76 => ⟨0, 177, 178, true⟩
  | 77 => ⟨0, 171, 0, true⟩
  | 78 => ⟨0, 272, 99, true⟩
  | 79 => ⟨0, 271, 270, true⟩
  | 86 => ⟨0, 90, 264, false⟩
  | 89 => ⟨0, 0, 261, false⟩
  | 91 => ⟨0, 0, 170, false⟩
  | 94 => ⟨0, 177, 255, true⟩
  | 98 => ⟨0, 0, 71, true⟩
  | 100 => ⟨0, 171, 78, false⟩
  | _ => ⟨0, 0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 350 350 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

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
end Inventory5

namespace Inventory6

def keys : List ℕ := [1, 2, 3, 4, 5, 7, 8, 12, 13, 14, 16, 19, 20, 21, 22, 23, 24, 25, 28, 30, 33, 35, 39, 41, 42, 43, 44, 45, 46, 47, 48, 50, 54, 57, 70, 72, 76, 77, 78, 79, 86, 89, 91, 94, 98, 100]
def labels : Finset ℕ := keys.toFinset

def row : ℕ → Entry 0
  | 1 => ⟨0, 302, 225, false⟩
  | 2 => ⟨0, 90, 261, true⟩
  | 3 => ⟨0, 94, 68, false⟩
  | 4 => ⟨0, 281, 250, true⟩
  | 5 => ⟨0, 137, 220, false⟩
  | 7 => ⟨0, 164, 170, true⟩
  | 8 => ⟨0, 284, 26, true⟩
  | 12 => ⟨0, 117, 55, true⟩
  | 13 => ⟨0, 164, 178, true⟩
  | 14 => ⟨0, 271, 255, true⟩
  | 16 => ⟨0, 292, 26, false⟩
  | 19 => ⟨0, 285, 250, true⟩
  | 20 => ⟨0, 272, 78, true⟩
  | 21 => ⟨0, 143, 170, true⟩
  | 22 => ⟨0, 94, 46, false⟩
  | 23 => ⟨0, 281, 226, true⟩
  | 24 => ⟨0, 70, 46, true⟩
  | 25 => ⟨0, 284, 0, true⟩
  | 28 => ⟨0, 253, 226, true⟩
  | 30 => ⟨0, 98, 68, false⟩
  | 33 => ⟨0, 143, 192, false⟩
  | 35 => ⟨0, 248, 0, false⟩
  | 39 => ⟨0, 137, 225, false⟩
  | 41 => ⟨0, 309, 0, true⟩
  | 42 => ⟨0, 129, 55, true⟩
  | 43 => ⟨0, 248, 35, false⟩
  | 44 => ⟨0, 92, 220, false⟩
  | 45 => ⟨0, 304, 225, false⟩
  | 46 => ⟨0, 70, 0, false⟩
  | 47 => ⟨0, 302, 178, false⟩
  | 48 => ⟨0, 253, 178, false⟩
  | 50 => ⟨0, 92, 170, false⟩
  | 54 => ⟨0, 117, 0, true⟩
  | 57 => ⟨0, 292, 42, false⟩
  | 70 => ⟨0, 0, 0, true⟩
  | 72 => ⟨0, 98, 98, false⟩
  | 76 => ⟨0, 177, 178, true⟩
  | 77 => ⟨0, 171, 0, true⟩
  | 78 => ⟨0, 272, 99, true⟩
  | 79 => ⟨0, 271, 270, true⟩
  | 86 => ⟨0, 90, 264, false⟩
  | 89 => ⟨0, 0, 261, false⟩
  | 91 => ⟨0, 0, 170, false⟩
  | 94 => ⟨0, 177, 255, true⟩
  | 98 => ⟨0, 0, 71, true⟩
  | 100 => ⟨0, 171, 78, false⟩
  | _ => ⟨0, 0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
def packing : Packing labels 350 350 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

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
end Inventory6

end W101.Six350
