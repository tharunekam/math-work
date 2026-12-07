prelude
import RamseyPaleyBase
import Init.Data.List.FinRange
import Init.Data.List.Nat.Pairwise

namespace Erdos77PaleyTernary

open Erdos77PaleyBase

private def diagonalTable : List Nat := [2,2,2,0,1,2,1,1,0,0,1,0,0,0,0,0,0]
private def rowTable : List (List Nat) := [[1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,1,0,0,0],[1,0,2,1,1,0,2,2,1,1,0,0,0],[0,0,1,0,1,1,1,1,2,1,1,1,0],[0,0,2,1,1,2,0,1,2,0,1,0,1],[0,2,0,2,1,2,0,0,1,1,0,1,1]]
private def columnTable : List (List Nat) := [[2,1,1,0,1,0,0,0,1,1,0,0,0,1,0,1,1],[1,1,2,1,1,0,1,0,0,0,1,1,0,0,0,1,0],[1,2,1,1,0,1,0,0,0,1,1,0,0,0,1,0,1],[0,1,1,0,1,1,0,1,0,0,0,1,1,0,0,0,1],[1,0,1,1,1,1,1,0,1,0,0,0,1,1,0,0,0],[0,1,0,1,1,2,1,1,0,1,0,0,0,1,1,0,0],[1,0,0,0,1,0,1,1,0,1,1,0,1,0,0,0,1],[0,0,0,1,0,1,1,1,1,1,0,1,0,0,0,1,1],[0,0,1,0,1,1,1,1,1,0,1,0,0,0,1,1,0],[0,0,0,1,1,0,0,0,1,0,1,1,0,1,1,0,1],[0,1,1,0,0,0,1,0,1,1,1,1,1,0,1,0,0],[0,0,1,1,0,0,0,1,0,1,1,0,1,1,0,1,0],[1,1,0,0,0,1,0,1,1,0,1,1,0,1,0,0,0]]
private def inverseTable : List (List Nat) := [[0,0,2,0,1,2,1,0,2,0,0,1,0],[2,1,2,2,1,1,0,1,0,2,2,1,1],[0,0,1,1,1,1,0,0,0,0,1,0,1],[0,1,2,0,2,2,0,1,2,2,1,0,1],[1,1,1,2,1,1,2,0,1,1,0,1,2],[2,1,1,2,1,0,2,0,0,1,2,2,0],[2,0,0,2,1,0,1,1,2,1,2,0,0],[0,0,1,1,0,0,2,0,1,2,0,0,0],[1,0,0,0,2,2,2,2,1,1,0,2,0],[0,1,1,1,2,0,0,0,0,2,0,0,2],[0,1,2,1,0,2,0,0,2,0,1,1,0],[1,0,1,0,1,2,2,0,0,0,1,2,0],[0,0,2,2,1,1,1,2,1,0,0,0,2]]
private def selectedTable : List Nat := [0,2,1,3,4,5,8,7,6,12,10,11,9]

def diagonal (v : Fin 17) : Nat := diagonalTable.getD v.val 0
def actual (u v : Fin 17) : Nat := if u=v then diagonal u else if red u.val v.val then 1 else 0
def left (u : Fin 17) (i : Fin 13) : Nat := (rowTable.getD u.val []).getD i.val 0
def right (i : Fin 13) (v : Fin 17) : Nat := (columnTable.getD i.val []).getD v.val 0
def inverse (i j : Fin 13) : Nat := (inverseTable.getD i.val []).getD j.val 0
def pivotRow (i : Fin 13) : Fin 17 := ⟨(selectedTable.getD i.val 0)%17,Nat.mod_lt _ (by decide)⟩
def pivotColumn (i : Fin 13) : Fin 17 := ⟨i.val,Nat.lt_trans i.isLt (by decide)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- Every one of the 289 entries of the completed Paley matrix is the
displayed product over the field with three elements. -/
theorem factor_certificate : ∀ u v : Fin 17,
    ((List.finRange 13).map (fun i => left u i * right i v)).sum%3 = actual u v := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The displayed thirteen pivot rows and columns attain that dimension. -/
theorem right_inverse_certificate : ∀ i j : Fin 13,
    ((List.finRange 13).map (fun k => actual (pivotRow i) (pivotColumn k) * inverse k j)).sum%3 =
      if i=j then 1 else 0 := by
  decide +kernel

end Erdos77PaleyTernary

#print axioms Erdos77PaleyTernary.factor_certificate
#print axioms Erdos77PaleyTernary.right_inverse_certificate
