import BallModel

/-! Finite identities for the three named rows. They express the exact
neighbor sets of the root and its two cubic neighbors in each possible shape. -/
namespace W402.BallRows
open W402.BallModel

def row (triangle : Bool) (i : Nat) : List Nat :=
  if i = 0 then [1,2]
  else if i = 1 then (if triangle then [0,2,3] else [0,3,4])
  else if i = 2 then (if triangle then [0,1,4] else [0,5,6])
  else []

def parent (triangle : Bool) (x : Nat) : Nat :=
  if triangle then (if x = 3 then 1 else 2) else (if x ≤ 4 then 1 else 2)

theorem row_stem : ∀ t : Bool, ∀ i : Fin 3, ∀ j : Fin 10,
    decide (j.val ∈ row t i.val) = stem t (i.val,j.val) := by decide +kernel

theorem touching_front : ∀ t : Bool, ∀ x : Fin 10, x.val ∈ frontier t →
    (parent t x.val = 1 ∨ parent t x.val = 2) ∧
    (∀ i : Fin 3, decide (x.val ∈ row t i.val) = decide (i.val = parent t x.val)) := by
  decide +kernel

theorem outside_front : ∀ t : Bool, ∀ x : Fin 10, x.val ∈ slots → x.val ∉ frontier t →
    ∀ i : Fin 3, x.val ∉ row t i.val := by decide +kernel

theorem neighbors_present : ∀ t : Bool, ∀ i : Fin 3, ∀ j : Fin 10,
    j.val ∈ row t i.val → j.val < (if t then 5 else 7) := by decide +kernel

end W402.BallRows
#print axioms W402.BallRows.row_stem
#print axioms W402.BallRows.touching_front
#print axioms W402.BallRows.outside_front
#print axioms W402.BallRows.neighbors_present
