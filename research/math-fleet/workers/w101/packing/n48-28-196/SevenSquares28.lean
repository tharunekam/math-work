/-!
# Seven side-28 first boards for the two-square N = 48 problem

The coordinates come from the W101 inventory in n48-28-196/cases.json.
The bounded-table construction uses the verified OblongCertificate and
W101Shelf packing interface. Each completion below targets the registered
coordinate witness OMA.R_mo_314229_R1.H2.
-/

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

private def packRows (A : Finset ℕ) (n half : ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range (n+1)) (single : ∀ k : Fin (n+1), (row k).group = 0)
    (hb : Bounds n A (fun _ => half) row) (hs : Separated n A row)
    (ha : (∑ k ∈ A, k * (k+1)) = (2*(half+1))*(2*(half+1))) :
    Packing A (2*(half+1)) (2*(half+1)) := by
  have small {k : ℕ} (hk : k ∈ A) : k < n+1 := Finset.mem_range.mp (subset hk)
  refine ⟨fun k => (row k).x, fun k => (row k).y, fun k => (row k).upright, ?_, ?_, ha⟩
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)

namespace Inventory5574
def labels : Finset ℕ := {3, 5, 6, 7, 9, 11, 13, 15}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 13, 9, false⟩
  | 5 => ⟨0, 7, 9, false⟩
  | 6 => ⟨0, 0, 0, false⟩
  | 7 => ⟨0, 0, 6, true⟩
  | 9 => ⟨0, 7, 0, false⟩
  | 11 => ⟨0, 17, 0, true⟩
  | 13 => ⟨0, 0, 14, true⟩
  | 15 => ⟨0, 13, 12, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 10000 in
def packing : Packing labels 28 28 := by
  apply packRows labels 15 13 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 28) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 48 \ labels) 196 196) :
    OMA.R_mo_314229_R1.H2 :=
  combine (a := 13) (b := 97) labels (by decide) packing other

end Inventory5574

namespace Inventory4d7e
def labels : Finset ℕ := {2, 3, 4, 5, 6, 7, 9, 11, 12, 15}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 5, 6, true⟩
  | 3 => ⟨0, 13, 9, false⟩
  | 4 => ⟨0, 0, 12, false⟩
  | 5 => ⟨0, 0, 6, true⟩
  | 6 => ⟨0, 0, 0, false⟩
  | 7 => ⟨0, 5, 9, false⟩
  | 9 => ⟨0, 7, 0, false⟩
  | 11 => ⟨0, 17, 0, true⟩
  | 12 => ⟨0, 0, 16, false⟩
  | 15 => ⟨0, 13, 12, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 10000 in
def packing : Packing labels 28 28 := by
  apply packRows labels 15 13 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 28) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 48 \ labels) 196 196) :
    OMA.R_mo_314229_R1.H2 :=
  combine (a := 13) (b := 97) labels (by decide) packing other

end Inventory4d7e

namespace Inventory4dd3
def labels : Finset ℕ := {1, 2, 5, 7, 8, 9, 11, 12, 15}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 16, 10, true⟩
  | 2 => ⟨0, 13, 10, false⟩
  | 5 => ⟨0, 8, 10, true⟩
  | 7 => ⟨0, 0, 0, false⟩
  | 8 => ⟨0, 0, 7, true⟩
  | 9 => ⟨0, 8, 0, true⟩
  | 11 => ⟨0, 17, 0, true⟩
  | 12 => ⟨0, 0, 16, false⟩
  | 15 => ⟨0, 13, 12, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 10000 in
def packing : Packing labels 28 28 := by
  apply packRows labels 15 13 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 28) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 48 \ labels) 196 196) :
    OMA.R_mo_314229_R1.H2 :=
  combine (a := 13) (b := 97) labels (by decide) packing other

end Inventory4dd3

namespace Inventory58f2
def labels : Finset ℕ := {2, 5, 6, 7, 8, 12, 13, 15}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 13, 9, true⟩
  | 5 => ⟨0, 7, 9, false⟩
  | 6 => ⟨0, 0, 0, false⟩
  | 7 => ⟨0, 0, 6, true⟩
  | 8 => ⟨0, 7, 0, true⟩
  | 12 => ⟨0, 15, 0, false⟩
  | 13 => ⟨0, 0, 14, true⟩
  | 15 => ⟨0, 13, 12, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 10000 in
def packing : Packing labels 28 28 := by
  apply packRows labels 15 13 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 28) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 48 \ labels) 196 196) :
    OMA.R_mo_314229_R1.H2 :=
  combine (a := 13) (b := 97) labels (by decide) packing other

end Inventory58f2

namespace Inventory8b7b
def labels : Finset ℕ := {1, 2, 4, 5, 6, 7, 9, 10, 12, 16}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 12, 17, true⟩
  | 2 => ⟨0, 10, 19, false⟩
  | 4 => ⟨0, 13, 17, false⟩
  | 5 => ⟨0, 0, 0, true⟩
  | 6 => ⟨0, 5, 0, false⟩
  | 7 => ⟨0, 10, 21, false⟩
  | 9 => ⟨0, 0, 19, false⟩
  | 10 => ⟨0, 18, 17, true⟩
  | 12 => ⟨0, 0, 6, true⟩
  | 16 => ⟨0, 12, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 10000 in
def packing : Packing labels 28 28 := by
  apply packRows labels 16 13 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 28) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 48 \ labels) 196 196) :
    OMA.R_mo_314229_R1.H2 :=
  combine (a := 13) (b := 97) labels (by decide) packing other

end Inventory8b7b

namespace Inventory107b1
def labels : Finset ℕ := {1, 5, 6, 8, 9, 10, 11, 17}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 6, 9, false⟩
  | 5 => ⟨0, 6, 10, true⟩
  | 6 => ⟨0, 0, 9, true⟩
  | 8 => ⟨0, 0, 0, true⟩
  | 9 => ⟨0, 8, 0, true⟩
  | 10 => ⟨0, 17, 0, false⟩
  | 11 => ⟨0, 0, 16, true⟩
  | 17 => ⟨0, 11, 10, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 10000 in
def packing : Packing labels 28 28 := by
  apply packRows labels 17 13 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 28) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 48 \ labels) 196 196) :
    OMA.R_mo_314229_R1.H2 :=
  combine (a := 13) (b := 97) labels (by decide) packing other

end Inventory107b1

namespace Inventory107c6
def labels : Finset ℕ := {2, 3, 7, 8, 9, 10, 11, 17}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 8, 14, false⟩
  | 3 => ⟨0, 8, 10, true⟩
  | 7 => ⟨0, 0, 0, false⟩
  | 8 => ⟨0, 0, 7, true⟩
  | 9 => ⟨0, 8, 0, true⟩
  | 10 => ⟨0, 17, 0, false⟩
  | 11 => ⟨0, 0, 16, true⟩
  | 17 => ⟨0, 11, 10, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 10000 in
def packing : Packing labels 28 28 := by
  apply packRows labels 17 13 row
  · decide +kernel
  · decide +kernel
  · unfold Bounds
    decide +kernel
  · unfold Separated
    decide +kernel
  · decide +kernel

theorem tiles : Tiles labels :=
  Oblongs314229.tiles_of_packing (s := 28) (by decide) labels _ _ _
    packing.bounds packing.sep packing.area

theorem finish (other : Packing (Finset.Icc 1 48 \ labels) 196 196) :
    OMA.R_mo_314229_R1.H2 :=
  combine (a := 13) (b := 97) labels (by decide) packing other

end Inventory107c6

end W101Side28

#print axioms W101Side28.combine
#print axioms W101Side28.Inventory5574.tiles
#print axioms W101Side28.Inventory5574.finish
#print axioms W101Side28.Inventory4d7e.tiles
#print axioms W101Side28.Inventory4d7e.finish
#print axioms W101Side28.Inventory4dd3.tiles
#print axioms W101Side28.Inventory4dd3.finish
#print axioms W101Side28.Inventory58f2.tiles
#print axioms W101Side28.Inventory58f2.finish
#print axioms W101Side28.Inventory8b7b.tiles
#print axioms W101Side28.Inventory8b7b.finish
#print axioms W101Side28.Inventory107b1.tiles
#print axioms W101Side28.Inventory107b1.finish
#print axioms W101Side28.Inventory107c6.tiles
#print axioms W101Side28.Inventory107c6.finish
