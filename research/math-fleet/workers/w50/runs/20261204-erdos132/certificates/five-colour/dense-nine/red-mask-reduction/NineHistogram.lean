import NineExteriorGeometry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos132.NineHistogram

open Finset Erdos132.PatternRestriction Erdos132.NineExteriorGeometry
open Erdos132.RedMask Erdos132.FiveColourRejection Erdos132.NineStarLink Erdos132.Coverage

def indicator (a b : Nat) : Nat := if b=a then 1 else 0

def triangle (n : Nat) (slot : Nat→Nat→Nat) : List Nat :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => decide (i<j)).map fun j => slot i j

private theorem range_flat_count (n a : Nat) (f : Nat→List Nat) :
    ((List.range n).flatMap f).count a=∑i∈range n,(f i).count a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem row_count (n a : Nat) (f : Nat→Nat) :
    ((List.range n).map f).count a=∑i∈range n,indicator a (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : f n=a
    · simp [List.range_succ,Finset.sum_range_succ,ih,indicator,h]
    · simp [List.range_succ,Finset.sum_range_succ,ih,indicator,h,Ne.symm h]

private theorem filtered_row (n a i : Nat) (f : Nat→Nat) :
    (((List.range n).filter fun j => decide (i<j)).map f).count a =
      ∑j∈range n,if i<j then indicator a (f j) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases ii : i<n <;> by_cases e : f n=a <;>
      simp [List.range_succ,Finset.sum_range_succ,ih,indicator,ii,e,eq_comm]

theorem triangle_count (n a : Nat) (f : Nat→Nat→Nat) :
    (triangle n f).count a=∑i∈range n,∑j∈range n,if i<j then indicator a (f i j) else 0 := by
  rw [triangle,range_flat_count]
  exact sum_congr rfl (fun i _ => filtered_row n a i (f i))

/-- Counting directed equal-colour pairs and dividing by two is exactly
counting the strict upper triangle. No table symmetry is assumed below
the diagonal. -/
theorem counted_triangle {n : Nat} (c : Colouring n 5) (a : Fin 5)
    (slot : Nat→Nat→Nat) (values : ∀i j : Fin n,i<j→(c i j).val=slot i.val j.val) :
    pairCount c a=(triangle n slot).count a.val := by
  classical
  let upper (i j : Fin n) : Nat := if i<j then indicator a.val (c i j).val else 0
  let arcs (p : Fin n×Fin n) : Prop := p.1≠p.2 ∧ label c p.1 p.2=a
  have point (i j : Fin n) : (if arcs (i,j) then 1 else 0)=upper i j+upper j i := by
    rcases lt_trichotomy i j with h|h|h
    · by_cases col : c i j=a
      · simp [arcs,upper,indicator,h,h.ne,h.asymm,label,min_eq_left h.le,max_eq_right h.le,col]
      · have diff : (c i j).val≠a.val := fun eq => col (Fin.ext eq)
        simp [arcs,upper,indicator,h,h.ne,h.asymm,label,min_eq_left h.le,max_eq_right h.le,col,diff]
    · subst j; simp [arcs,upper]
    · by_cases col : c j i=a
      · simp [arcs,upper,indicator,h,h.ne.symm,h.asymm,label,min_eq_right h.le,max_eq_left h.le,col]
      · have diff : (c j i).val≠a.val := fun eq => col (Fin.ext eq)
        simp [arcs,upper,indicator,h,h.ne.symm,h.asymm,label,min_eq_right h.le,max_eq_left h.le,col,diff]
  have rev : (∑i : Fin n,∑j : Fin n,upper j i)=∑i : Fin n,∑j : Fin n,upper i j := sum_comm
  have doubled : Fintype.card {p : Fin n×Fin n // arcs p} =
      (∑i : Fin n,∑j : Fin n,upper i j)+(∑i : Fin n,∑j : Fin n,upper i j) := by
    calc
      _ = ∑p : Fin n×Fin n, if arcs p then 1 else 0 := by
        rw [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
      _ = ∑i : Fin n,∑j : Fin n, if arcs (i,j) then 1 else 0 := by
        rw [←Finset.univ_product_univ,Finset.sum_product]
      _ = _ := by simp_rw [point,Finset.sum_add_distrib]; rw [rev]
  have half : pairCount c a=∑i : Fin n,∑j : Fin n,upper i j := by
    change Fintype.card {p : Fin n×Fin n // arcs p}/2=_
    rw [doubled]
    omega
  rw [half,triangle_count]
  simp_rw [Finset.sum_range]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases lt : i<j
  · have num : i.val<j.val := lt
    simp only [upper,if_pos lt,if_pos num,values i j lt]
  · have num : ¬i.val<j.val := lt
    simp only [upper,if_neg lt,if_neg num]

/-- Adding one site increases its colour count exactly by the specified
spoke row. Only strict upper-triangle entries are used. -/
theorem grow (n a : Nat) (first next : Nat→Nat→Nat) (row : Nat→Nat)
    (interior : ∀i j,i<j→j<n→next i j=first i j)
    (outer : ∀i,i<n→next i n=row i) :
    (triangle (n+1) next).count a=(triangle n first).count a+((List.range n).map row).count a := by
  rw [triangle_count,triangle_count,row_count,sum_range_succ]
  have last : (∑j∈range (n+1),if n<j then indicator a (next n j) else 0)=0 := by
    apply sum_eq_zero
    intro j hj
    have le := mem_range.mp hj
    rw [if_neg (by omega)]
  rw [last,add_zero,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have small := mem_range.mp hi
  rw [sum_range_succ,if_pos small,outer i small]
  apply congrArg (fun u => u+indicator a (row i))
  apply sum_congr rfl
  intro j hj
  by_cases lt : i<j
  · rw [if_pos lt,if_pos lt,interior i j lt (mem_range.mp hj)]
  · rw [if_neg lt,if_neg lt]

end Erdos132.NineHistogram
#print axioms Erdos132.NineHistogram.counted_triangle
#print axioms Erdos132.NineHistogram.grow
