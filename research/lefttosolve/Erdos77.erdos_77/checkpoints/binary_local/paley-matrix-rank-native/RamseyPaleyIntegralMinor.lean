module
prelude
public import Init.Data.Nat.Lemmas
public import RamseyPaleyBase
public import Init.Data.List.FinRange
public import Init.Data.List.Nat.Pairwise
public import Init.Data.Int.Lemmas

@[expose] public section
namespace Erdos77PaleyMinor

open Erdos77PaleyBase

def cols : List Nat := [8,9,11,12,13,14,15,16]

def row (removed : Fin 17) (i : Fin 8) : Fin 17 :=
  ⟨(removed.val + 7 + i.val)%17, Nat.mod_lt _ (by decide)⟩

def col (removed : Fin 17) (i : Fin 8) : Fin 17 :=
  ⟨(removed.val + 7 + cols.getD i.val 0)%17, Nat.mod_lt _ (by decide)⟩

def entry (i j : Fin 8) : Int := if red i.val (cols.getD j.val 0) then 1 else 0

def invTable : List (List Int) := [[0,-2,-2,1,-1,1,1,1],[-1,4,3,-3,3,-2,-2,0],[0,-3,-2,2,-2,2,1,1],[-1,5,4,-3,4,-3,-2,-1],[1,-3,-2,2,-2,2,1,0],[0,-1,-1,1,-1,1,1,0],[0,3,3,-2,2,-2,-1,-1],[1,-2,-2,2,-2,1,1,0]]
def inverse (i j : Fin 8) : Int := (invTable.getD i.val []).getD j.val 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem addresses : ∀ (v : Fin 17) (i j : Fin 8),
    row v i ≠ v ∧ col v i ≠ v ∧ row v i ≠ col v j ∧
    (row v i = row v j ↔ i=j) ∧ (col v i=col v j ↔ i=j) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem translated : ∀ (v : Fin 17) (i j : Fin 8),
    (if red (row v i).val (col v j).val then (1:Int) else 0) = entry i j := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- Multiplication by the displayed integral matrix is exactly the identity.
This certificate is valid after mapping the entries into any field. -/
theorem integer_inverse : ∀ (i j : Fin 8),
    ((List.finRange 8).map (fun h => entry i h * inverse h j)).sum = if i=j then 1 else 0 := by
  decide +kernel

def masks : List Nat := [1,2,4,8,16,32,64,128,215,121,242,51,102,204,79,158,235]

def coefficient (v : Fin 17) (i : Fin 8) : Nat := (masks.getD v.val 0 / 2^i.val)%2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- Every actual Paley adjacency row is the stated binary combination of
the first eight rows. This gives the matching binary rank upper certificate. -/
theorem binary_row_span : ∀ (v w : Fin 17),
    (if red v.val w.val then 1 else 0) =
      (((List.finRange 8).map (fun i => coefficient v i * (if red i.val w.val then 1 else 0))).sum)%2 := by
  decide +kernel

end Erdos77PaleyMinor

#print axioms Erdos77PaleyMinor.addresses
#print axioms Erdos77PaleyMinor.translated
#print axioms Erdos77PaleyMinor.integer_inverse
#print axioms Erdos77PaleyMinor.binary_row_span
