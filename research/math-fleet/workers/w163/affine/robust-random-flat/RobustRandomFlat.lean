import Std

namespace W163.RobustRandomFlat

-- Each row lists which of a formerly good flat's lines were edited.
def markWeight : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + markWeight bs

def touched : List Bool → Bool
  | [] => false
  | b :: bs => b || touched bs

def touchedCount : List (List Bool) → Nat
  | [] => 0
  | r :: rs => (if touched r then 1 else 0) + touchedCount rs

def untouchedCount : List (List Bool) → Nat
  | [] => 0
  | r :: rs => (if touched r then 0 else 1) + untouchedCount rs

def totalMarks : List (List Bool) → Nat
  | [] => 0
  | r :: rs => markWeight r + totalMarks rs

theorem touched_le_weight (r : List Bool) :
    (if touched r then 1 else 0) ≤ markWeight r := by
  induction r with
  | nil => decide
  | cons b bs ih =>
      cases b with
      | false => simpa [touched, markWeight] using ih
      | true => simp [touched, markWeight] <;> omega

theorem touched_le_marks (rows : List (List Bool)) :
    touchedCount rows ≤ totalMarks rows := by
  induction rows with
  | nil => decide
  | cons r rs ih =>
      have hr := touched_le_weight r
      simp only [touchedCount, totalMarks]
      omega

theorem partition_rows (rows : List (List Bool)) :
    touchedCount rows + untouchedCount rows = rows.length := by
  induction rows with
  | nil => decide
  | cons r rs ih =>
      simp only [touchedCount, untouchedCount, List.length_cons]
      cases touched r <;> simp <;> omega

-- Abstract incidence consequence used before the analytic variance estimate.
theorem survivor_lower_bound (rows : List (List Bool)) :
    rows.length ≤ totalMarks rows + untouchedCount rows := by
  have h1 := touched_le_marks rows
  have h2 := partition_rows rows
  omega

def xor4 (a b c d : Bool) : Bool := ((a ^^ b) ^^ c) ^^ d
def tri (a b c : Bool) : Bool := (a ^^ b) ^^ c

theorem xor4_distrib (a b c d e f g h : Bool) :
    xor4 (a ^^ e) (b ^^ f) (c ^^ g) (d ^^ h) =
      (xor4 a b c d ^^ xor4 e f g h) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> decide

theorem tetra_coboundary (ab ac ad bc bd cd : Bool) :
    xor4 (tri ab ac bc) (tri ab ad bd)
      (tri ac ad cd) (tri bc bd cd) = false := by
  cases ab <;> cases ac <;> cases ad <;> cases bc <;>
    cases bd <;> cases cd <;> decide

theorem tetraGauge (a b c d ab ac ad bc bd cd : Bool) :
    xor4 (a ^^ tri ab ac bc) (b ^^ tri ab ad bd)
      (c ^^ tri ac ad cd) (d ^^ tri bc bd cd) =
      xor4 a b c d := by
  rw [xor4_distrib, tetra_coboundary] <;> cases xor4 a b c d <;> decide

theorem noEdit (a b c d e f g h : Bool)
    (he : e = false) (hf : f = false) (hg : g = false) (hh : h = false) :
    xor4 (a ^^ e) (b ^^ f) (c ^^ g) (d ^^ h) = xor4 a b c d := by
  rw [he, hf, hg, hh]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

#print axioms touched_le_weight
#print axioms touched_le_marks
#print axioms partition_rows
#print axioms survivor_lower_bound
#print axioms xor4_distrib
#print axioms tetra_coboundary
#print axioms tetraGauge
#print axioms noEdit

end W163.RobustRandomFlat
