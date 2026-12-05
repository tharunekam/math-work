import TriangleProfiles

namespace Erdos77PaleyPath

open Erdos77TriangleSharpness
open Erdos77TriangleProfiles

def residue (d : Nat) : Bool := decide (d ∈ [1,2,4,8,9,13,15,16])

/-- The residues modulo 17 are closed under negation, so the absolute
difference gives the Paley coloring on representatives 0 through 16. -/
def paley (a b : Nat) : Bool := residue (max a b - min a b)

def sameSix (a b c d e f : Bool) : Bool :=
  (a == b) && (a == c) && (a == d) && (a == e) && (a == f)

private def origin (x y z : Nat) : Bool :=
  sameSix (residue x) (residue y) (residue z)
    (residue (y-x)) (residue (z-x)) (residue (z-y))

private def palette (color : Bool) : List Nat :=
  if color then [1,2,4,8,9,13,15,16] else [3,5,6,7,10,11,12,14]

private theorem in_palette :
    ∀ x : Fin 17, 0 < x → x.val ∈ palette (residue x.val) := by decide +kernel

private def safeTriple (col : Bool) (x y z : Nat) : Bool :=
  !(decide (x < y ∧ y < z) && (residue (y-x) == col) &&
    (residue (z-x) == col) && (residue (z-y) == col))

private theorem palette_check (col : Bool) :
    (palette col).all (fun x => (palette col).all (fun y =>
      (palette col).all (safeTriple col x y))) = true := by
  cases col <;> decide +kernel

private theorem all_equal (a b c d e f : Bool) (h : sameSix a b c d e f ≠ false) :
    b = a ∧ c = a ∧ d = a ∧ e = a ∧ f = a := by decide +revert

private theorem origin_avoids (x y z : Fin 17) (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    origin x.val y.val z.val = false := by
  by_cases h : origin x.val y.val z.val = false
  · exact h
  have eqs := all_equal _ _ _ _ _ _ h
  let col := residue x.val
  have mx : x.val ∈ palette col := in_palette x hx
  have my : y.val ∈ palette col := by
    change y.val ∈ palette (residue x.val)
    rw [← eqs.1]
    exact in_palette y (Nat.lt_trans hx hxy)
  have mz : z.val ∈ palette col := by
    change z.val ∈ palette (residue x.val)
    rw [← eqs.2.1]
    exact in_palette z (Nat.lt_trans (Nat.lt_trans hx hxy) hyz)
  have checked := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (palette_check col) x.val mx) y.val my) z.val mz
  have hs : x.val < y.val ∧ y.val < z.val := ⟨hxy, hyz⟩
  simp [safeTriple, hs, col, eqs.2.2.1, eqs.2.2.2.1, eqs.2.2.2.2] at checked

/-- Every four-subset of the 17-vertex source avoids a monochromatic clique. -/
theorem paley17_avoids (i j k l : Nat) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hl : l < 17) : sameSix (paley i j) (paley i k) (paley i l)
      (paley j k) (paley j l) (paley k l) = false := by
  let x : Fin 17 := ⟨j-i, by omega⟩
  let y : Fin 17 := ⟨k-i, by omega⟩
  let z : Fin 17 := ⟨l-i, by omega⟩
  have hx : 0 < x := by change 0 < j-i; omega
  have hxy : x < y := by change j-i < k-i; omega
  have hyz : y < z := by change k-i < l-i; omega
  have h := origin_avoids x y z hx hxy hyz
  dsimp only [origin, x, y, z] at h
  rw [show k-i-(j-i)=k-j by omega, show l-i-(j-i)=l-j by omega,
    show l-i-(k-i)=l-k by omega] at h
  have hik := Nat.lt_trans hij hjk
  have hjl := Nat.lt_trans hjk hkl
  have hil := Nat.lt_trans hik hkl
  simpa only [paley, Nat.max_eq_right (Nat.le_of_lt hij), Nat.min_eq_left (Nat.le_of_lt hij),
    Nat.max_eq_right (Nat.le_of_lt hik), Nat.min_eq_left (Nat.le_of_lt hik), Nat.max_eq_right (Nat.le_of_lt hil),
    Nat.min_eq_left (Nat.le_of_lt hil), Nat.max_eq_right (Nat.le_of_lt hjk), Nat.min_eq_left (Nat.le_of_lt hjk),
    Nat.max_eq_right (Nat.le_of_lt hjl), Nat.min_eq_left (Nat.le_of_lt hjl), Nat.max_eq_right (Nat.le_of_lt hkl),
    Nat.min_eq_left (Nat.le_of_lt hkl)] using h

/-- Sorted labels in the mixed common neighborhood of red anchor 0 and blue anchor 1. -/
theorem mixed_neighborhood :
    ∀ v : Fin 17, (v.val ≠ 0 ∧ v.val ≠ 1 ∧ paley 0 v.val = true ∧ paley 1 v.val = false) ↔
      v.val ∈ [4,8,13,15] := by decide +kernel

/-- Source labels for anchors, one old endpoint, and four new endpoints.
The old 4 and new 4 belong to distinct copies. -/
def label (i : Fin 7) : Nat :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val = 2 then 4
  else if i.val = 3 then 4 else if i.val = 4 then 13 else if i.val = 5 then 8 else 15

def crossing (S : Grid Bool) (newIndex : Nat) : Bool :=
  if newIndex = 3 then S.tl else if newIndex = 4 then S.tr
  else if newIndex = 5 then S.bl else S.br

def painted7 (S : Grid Bool) (i j : Fin 7) : Bool :=
  let p := min i.val j.val
  let q := max i.val j.val
  if p = 2 ∧ 3 ≤ q then !crossing S q else paley (label i) (label j)

def colored7 (color : Bool) (S : Grid Bool) (i j k l : Fin 7) : Bool :=
  (painted7 S i j == color) && (painted7 S i k == color) && (painted7 S i l == color) &&
    (painted7 S j k == color) && (painted7 S j l == color) && (painted7 S k l == color)

private structure Quad where
  i : Fin 7
  j : Fin 7
  k : Fin 7
  l : Fin 7
  deriving DecidableEq

private def quads : List Quad := [
  ⟨0,1,2,3⟩, ⟨0,1,2,4⟩, ⟨0,1,2,5⟩, ⟨0,1,2,6⟩, ⟨0,1,3,4⟩,
  ⟨0,1,3,5⟩, ⟨0,1,3,6⟩, ⟨0,1,4,5⟩, ⟨0,1,4,6⟩, ⟨0,1,5,6⟩,
  ⟨0,2,3,4⟩, ⟨0,2,3,5⟩, ⟨0,2,3,6⟩, ⟨0,2,4,5⟩, ⟨0,2,4,6⟩,
  ⟨0,2,5,6⟩, ⟨0,3,4,5⟩, ⟨0,3,4,6⟩, ⟨0,3,5,6⟩, ⟨0,4,5,6⟩,
  ⟨1,2,3,4⟩, ⟨1,2,3,5⟩, ⟨1,2,3,6⟩, ⟨1,2,4,5⟩, ⟨1,2,4,6⟩,
  ⟨1,2,5,6⟩, ⟨1,3,4,5⟩, ⟨1,3,4,6⟩, ⟨1,3,5,6⟩, ⟨1,4,5,6⟩,
  ⟨2,3,4,5⟩, ⟨2,3,4,6⟩, ⟨2,3,5,6⟩, ⟨2,4,5,6⟩, ⟨3,4,5,6⟩]

private def increasing (q : Quad) : Bool := decide (q.i < q.j ∧ q.j < q.k ∧ q.k < q.l)

private theorem listed_in_order : quads.all increasing = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem covers :
    ∀ i j k l : Fin 7, i < j → j < k → k < l → (⟨i,j,k,l⟩ : Quad) ∈ quads := by
  decide +kernel

private def clean (color : Bool) (S : Grid Bool) (q : Quad) : Bool :=
  !(colored7 color S q.i q.j q.k q.l)

set_option maxRecDepth 8192 in
private theorem check_list (color : Bool) (S : Grid Bool) :
    quads.all (clean color S) =
      (if color then pathHitRed S.tl S.tr S.bl S.br else pathSafeBlue S.tl S.tr S.bl S.br) := by
  obtain ⟨a,b,c,d⟩ := S
  cases color <;> cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- Check each color separately on every paint. The list contains every
increasing four-tuple and only increasing four-tuples. -/
theorem full_path_model (color : Bool) (S : Grid Bool) :
    (∀ i j k l : Fin 7, i < j → j < k → k < l → colored7 color S i j k l = false) ↔
      (if color then pathHitRed S.tl S.tr S.bl S.br else pathSafeBlue S.tl S.tr S.bl S.br) =
        true := by
  rw [← check_list color S, List.all_eq_true]
  constructor
  · intro h q hq
    have sorted : q.i < q.j ∧ q.j < q.k ∧ q.k < q.l :=
      of_decide_eq_true (List.all_eq_true.mp listed_in_order q hq)
    simpa [clean] using h q.i q.j q.k q.l sorted.1 sorted.2.1 sorted.2.2
  · intro h i j k l hij hjk hkl
    have value := h ⟨i,j,k,l⟩ (covers i j k l hij hjk hkl)
    simpa [clean] using value

#print axioms paley17_avoids
#print axioms mixed_neighborhood
#print axioms full_path_model

end Erdos77PaleyPath
