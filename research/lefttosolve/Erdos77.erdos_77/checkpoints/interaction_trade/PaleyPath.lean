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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem origin_avoids :
    ∀ x y z : Fin 17, 0 < x → x < y → y < z → origin x.val y.val z.val = false := by
  decide +kernel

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
  have hik := hij.trans hjk
  have hjl := hjk.trans hkl
  have hil := hik.trans hkl
  simpa only [paley, Nat.max_eq_right hij.le, Nat.min_eq_left hij.le,
    Nat.max_eq_right hik.le, Nat.min_eq_left hik.le, Nat.max_eq_right hil.le,
    Nat.min_eq_left hil.le, Nat.max_eq_right hjk.le, Nat.min_eq_left hjk.le,
    Nat.max_eq_right hjl.le, Nat.min_eq_left hjl.le, Nat.max_eq_right hkl.le,
    Nat.min_eq_left hkl.le] using h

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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
/-- Check each color separately on all sixteen paints. This identifies the two
hitting/forbidden families, including the candidates that fail only one color. -/
theorem full_path_model (color : Bool) (S : Grid Bool) :
    (∀ i j k l : Fin 7, i < j → j < k → k < l → colored7 color S i j k l = false) ↔
      (if color then pathHitRed S.tl S.tr S.bl S.br else pathSafeBlue S.tl S.tr S.bl S.br) =
        true := by
  obtain ⟨a,b,c,d⟩ := S
  decide +revert +kernel

#print axioms paley17_avoids
#print axioms mixed_neighborhood
#print axioms full_path_model

end Erdos77PaleyPath
