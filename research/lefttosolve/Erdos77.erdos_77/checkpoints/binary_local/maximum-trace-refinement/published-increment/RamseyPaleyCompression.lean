prelude
import RamseyPaleyBase
import Init.Data.List.Lemmas
import Init.Omega

namespace Erdos77PaleyCompression

open Erdos77PaleyBase

/-- Vertices of the five-cycle in cyclic order, followed by two isolates. -/
def reps : List Nat := [9,6,10,12,4,5,15]
def point (i : Nat) := reps[i]?.getD 9

/-- Collapse the three non-priced outsiders and the two pairs along the tail. -/
def project (v : Nat) : Nat :=
  if v == 9 then 0 else if v == 6 then 1 else
  if v == 10 || v == 14 then 2 else if v == 12 then 3 else
  if v == 4 then 4 else if v == 2 || v == 5 || v == 16 then 5 else 6

def actualRows := witnesses.map witnessSet

theorem exact_actual_rows : actualRows = [[2,9,16],[6,10,14],[2,5,16],[10,12,14],[4,12,13],[5,11,16],[4,9,16],[11,13,15],[13,14,15],[6,9,16]] := by
  decide +kernel

def hit (x y : Nat) : Bool :=
  actualRows.any (fun row => row.contains x && row.contains y)

def smallHit (i j : Nat) : Bool :=
  i == j || (i < 5 && j < 5 && ((i+1)%5 == j || (j+1)%5 == i))

/-- The chosen transversal is an induced pentagon and two isolated vertices. -/
theorem exact_section :
    (List.range 7).all (fun i => outside.contains (point i) && project (point i) == i &&
      (List.range 7).all (fun j => hit (point i) (point j) == smallHit i j)) = true := by
  simp only [hit, exact_actual_rows]
  decide +kernel

/-- A conflict between projected labels always witnesses a conflict of the original letters. -/
theorem projection_certificate :
    outside.all (fun x => decide (project x < 7) && outside.all
      (fun y => !(smallHit (project x) (project y)) || hit x y)) = true := by
  simp only [hit, exact_actual_rows]
  decide +kernel

private theorem and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> simp_all

theorem projection_reflects (x y : Nat) (hx : x ∈ outside) (hy : y ∈ outside)
    (h : smallHit (project x) (project y) = true) : hit x y = true := by
  have r := List.all_eq_true.mp projection_certificate x hx
  have u := List.all_eq_true.mp (and_right r) y hy
  simpa [h] using u

theorem section_exact (i j : Nat) (hi : i ∈ List.range 7) (hj : j ∈ List.range 7) :
    hit (point i) (point j) = smallHit i j := by
  have r := List.all_eq_true.mp exact_section i hi
  exact beq_iff_eq.mp (List.all_eq_true.mp (and_right r) j hj)

/-- Five pentagon-code words, eight mixed words and four isolate words. -/
def code : List (Nat × Nat) :=
  [(9,9),(6,10),(10,4),(12,6),(4,12),
   (9,5),(9,15),(10,5),(10,15),(5,9),(15,9),(5,10),(15,10),
   (5,5),(5,15),(15,5),(15,15)]

/-- A genuine seventeen-word construction where every product of two of
the ten actual old-edge witness blocks contains at most one selected word. -/
theorem seventeen_witness :
    code.length = 17 ∧ code.eraseDups.length = 17 ∧
    code.all (fun p => outside.contains p.1 && outside.contains p.2) = true ∧
    actualRows.all (fun e => actualRows.all (fun d =>
      decide ((code.filter (fun p => e.contains p.1 &&
        d.contains p.2)).length ≤ 1))) = true := by
  rw [exact_actual_rows]
  decide +kernel

end Erdos77PaleyCompression

#print axioms Erdos77PaleyCompression.exact_actual_rows
#print axioms Erdos77PaleyCompression.exact_section
#print axioms Erdos77PaleyCompression.projection_certificate
#print axioms Erdos77PaleyCompression.projection_reflects
#print axioms Erdos77PaleyCompression.section_exact
#print axioms Erdos77PaleyCompression.seventeen_witness
