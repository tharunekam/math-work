import Mathlib

open scoped BigOperators

namespace Erdos77PaleyTernary

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def permutation (s : Bool) : Array ℕ := (if s then #[0,1,2,3,4,5,6,7,8,9,10,11,14,12,13,15,16] else #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16])
private def diagonal (s : Bool) : Array ℕ := (if s then #[1,1,2,0,1,0,1,1,0,1,0,2,1,1,0,0,0] else #[2,2,2,0,1,2,1,1,0,0,1,0,0,0,0,0,0])

def entry (q : ℕ) (s : Bool) (i j : ℕ) : ZMod q :=
  let u := (permutation s).getD i 0
  let v := (permutation s).getD j 0
  ((if u=v then (diagonal s).getD u 0
    else if ([1,2,4,8,9,13,15,16] : List ℕ).contains ((v+17-u)%17) then 1 else 0) : ℕ)

private def raw (q width : ℕ) (xs : Array ℕ) (i j : ℕ) : ZMod q :=
  (xs.getD (i*width+j) 0 : ℕ)

def pivot (s : Bool) : Matrix (Fin 13) (Fin 13) (ZMod 9) :=
  fun i j => entry 9 s i.val j.val

def pivotInverse (s : Bool) : Matrix (Fin 13) (Fin 13) (ZMod 9) :=
  fun i j => raw 9 13 (if s then #[6,6,0,8,6,1,3,6,3,7,8,8,0,6,3,0,4,8,8,6,0,4,6,1,8,0,0,0,4,6,4,1,1,7,2,8,7,2,1,8,4,6,4,0,3,5,0,1,8,6,6,6,6,8,4,0,3,6,0,8,0,6,4,7,2,1,8,1,3,6,5,1,5,1,1,4,2,4,3,6,1,5,0,1,3,1,5,3,8,0,0,6,0,7,0,8,5,1,3,0,6,3,4,0,3,4,2,1,0,1,5,0,6,3,8,2,5,7,6,8,8,6,1,3,6,3,6,8,0,1,8,1,7,6,4,4,8,3,8,8,5,8,6,8,8,2,6,7,2,0,4,2,0,8,4,2,0,0,1,6,2,4,0,0,5,1,6,2,0] else #[3,2,6,6,4,8,5,6,4,6,3,1,0,2,2,7,8,1,7,3,7,3,1,8,7,5,6,7,3,1,7,1,0,3,0,7,4,6,0,6,8,1,3,8,2,8,4,6,1,7,3,2,4,1,7,8,1,4,1,0,2,8,3,4,1,8,7,1,2,4,6,0,3,8,0,5,8,7,5,3,0,8,1,0,2,1,1,3,5,3,1,6,7,3,4,0,3,1,6,2,3,3,0,8,4,3,0,6,2,8,1,2,8,6,6,5,7,6,1,7,1,8,0,3,3,6,2,0,3,5,3,8,4,7,3,5,5,3,6,0,1,1,3,1,7,6,3,4,8,3,0,5,3,1,5,6,0,5,0,2,1,7,1,8,7,5,3,6,0]) i.val j.val

private def table {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private theorem table_sound {m n : ℕ} {K : Type*} [DecidableEq K]
    (A B : Matrix (Fin m) (Fin n) K) (h : table A B = true) : A = B := by
  unfold table at h
  funext i j
  have row := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp row j (List.mem_finRange j))

theorem both_pivots (s : Bool) (i j : Fin 13) :
    (pivot s * pivotInverse s) i j = (1 : Matrix (Fin 13) (Fin 13) (ZMod 9)) i j :=
  by
    have check : ∀ t : Bool, table (pivot t * pivotInverse t) 1 = true := by decide +kernel
    exact congrFun (congrFun (table_sound _ _ (check s)) i) j

def radical (s : Bool) : Matrix (Fin 17) (Fin 4) (ZMod 3) :=
  fun i j => raw 3 4 (if s then #[0,2,1,1,2,0,1,1,2,2,0,2,1,2,2,1,2,0,0,0,1,2,1,2,0,2,1,1,0,1,0,0,2,1,1,2,1,0,2,2,2,1,2,1,1,1,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1] else #[2,0,0,0,1,2,1,0,0,0,0,1,2,0,2,1,2,2,2,2,0,2,1,1,2,1,1,2,1,2,2,0,1,2,0,0,0,0,2,2,0,2,2,0,0,2,0,2,2,2,0,2,1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]) i.val j.val

def completion (s : Bool) : Matrix (Fin 17) (Fin 17) (ZMod 3) :=
  fun i j => entry 3 s i.val j.val

theorem both_radicals (s : Bool) (i : Fin 17) (j : Fin 4) :
    (completion s * radical s) i j = 0 :=
  (by decide +kernel : ∀ (t : Bool) (v : Fin 17) (w : Fin 4),
    (completion t * radical t) v w = 0) s i j

def firstIndex : Fin 10 → Fin 4 := ![0,0,0,0,1,1,1,2,2,3]
def secondIndex : Fin 10 → Fin 4 := ![0,1,2,3,1,2,3,2,3,3]
def differential (s : Bool) (p : Fin 10) (j : Fin 17) : ZMod 3 :=
  radical s j (firstIndex p) * radical s j (secondIndex p)

def firstTen : Matrix (Fin 10) (Fin 10) (ZMod 3) :=
  fun p j => differential false p ⟨j.val, by omega⟩

def tangentInverse : Matrix (Fin 10) (Fin 10) (ZMod 3) :=
  fun i j => raw 3 10 #[1,2,0,1,1,0,1,0,0,0,0,0,1,2,0,2,1,2,1,0,0,2,2,1,2,2,0,0,2,1,0,0,2,1,0,2,1,0,0,0,0,1,2,2,1,2,2,0,0,0,0,2,2,2,2,2,2,0,0,0,0,2,0,0,2,0,2,0,0,0,0,2,1,2,2,0,2,2,1,0,0,2,0,1,0,0,0,2,1,0,0,2,1,0,2,1,2,0,1,0] i.val j.val

theorem smooth_tangent (i j : Fin 10) :
    (firstTen * tangentInverse) i j = (1 : Matrix (Fin 10) (Fin 10) (ZMod 3)) i j :=
  congrFun (congrFun (table_sound (firstTen * tangentInverse) 1 (by decide +kernel)) i) j

def obstruction : Fin 10 → ZMod 3 := fun p => raw 3 10 #[0,2,2,2,0,2,2,0,1,0] 0 p.val
def errorDigit : Fin 10 → ℕ := ![2,0,2,2,2,2,2,0,1,0]

theorem singular_tangent (j : Fin 17) :
    (∑ p : Fin 10, obstruction p * differential true p j) = 0 :=
  (by decide +kernel : ∀ v : Fin 17, (∑ p : Fin 10, obstruction p * differential true p v) = 0) j

theorem inconsistent_digit :
    (∑ p : Fin 10, obstruction p * (errorDigit p : ZMod 3)) ≠ 0 := by decide +kernel

def lowerB : Matrix (Fin 4) (Fin 13) (ZMod 9) := fun i j => entry 9 true (13+i.val) j.val
def upperB : Matrix (Fin 13) (Fin 4) (ZMod 9) := fun i j => entry 9 true i.val (13+j.val)
def schurNine (i j : Fin 4) : ZMod 9 :=
  entry 9 true (13+i.val) (13+j.val) - ((lowerB * pivotInverse true) * upperB) i j

theorem obstruction_from_schur (p : Fin 10) :
    schurNine (firstIndex p) (secondIndex p) = (3 : ZMod 9) * (errorDigit p : ZMod 9) :=
  (by decide +kernel : ∀ v : Fin 10, schurNine (firstIndex v) (secondIndex v) =
    (3 : ZMod 9) * (errorDigit v : ZMod 9)) p

end Erdos77PaleyTernary

#print axioms Erdos77PaleyTernary.both_pivots
#print axioms Erdos77PaleyTernary.both_radicals
#print axioms Erdos77PaleyTernary.smooth_tangent
#print axioms Erdos77PaleyTernary.singular_tangent
#print axioms Erdos77PaleyTernary.inconsistent_digit
#print axioms Erdos77PaleyTernary.obstruction_from_schur
