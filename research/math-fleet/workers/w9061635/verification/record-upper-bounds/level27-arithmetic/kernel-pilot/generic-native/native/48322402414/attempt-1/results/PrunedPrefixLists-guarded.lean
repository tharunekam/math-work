import Mathlib

namespace WilsonCRT
open Finset

theorem lower_product_of_sorted {xs ys : List ℕ} (sub : ys.Sublist xs)
    (sorted : xs.Pairwise (· ≤ ·)) : (xs.take ys.length).prod ≤ ys.prod := by
  induction sub with
  | slnil => simp
  | @cons ys xs a h ih =>
    have hs := List.pairwise_cons.mp sorted
    cases ys with
    | nil => simp
    | cons b tl =>
      have hlen := h.length_le
      have hk : tl.length < xs.length := by simpa using hlen
      apply le_trans _ (ih hs.2)
      rw [List.length_cons, List.take_succ_cons, List.prod_cons,
        List.take_succ_eq_append_getElem hk, List.prod_append, List.prod_singleton]
      rw [mul_comm a]
      exact Nat.mul_le_mul_left _ (hs.1 _ (List.getElem_mem _))
  | cons_cons a h ih =>
    have hs := List.pairwise_cons.mp sorted
    simp only [List.length_cons,List.take_succ_cons,List.prod_cons]
    exact Nat.mul_le_mul_left _ (ih hs.2)


/-- Enumerate only selected prime subsets whose product respects a positive
cap. The sorted prefix furnishes a certified lower bound at every node. -/
def smallSubsets (cap : ℕ) : List ℕ → ℕ → ℕ → List (List ℕ)
  | _,0,acc => if acc≤cap then [[]] else []
  | [],_+1,_ => []
  | p::ps,k+1,acc =>
    if cap<acc*((p::ps).take (k+1)).prod then [] else
      (smallSubsets cap ps k (acc*p)).map (List.cons p) ++ smallSubsets cap ps (k+1) acc

/-- All members of an actual support survive the product-based pruning.
The proof requires only sorted input, including supports selected far below
the complete pronic bound. -/
theorem smallSubsets_complete (cap : ℕ) {xs ys : List ℕ}
    (sub : ys.Sublist xs) (sorted : xs.Pairwise (·≤·))
    (acc : ℕ) (bounded : acc*ys.prod≤cap) :
    ys ∈ smallSubsets cap xs ys.length acc := by
  induction sub generalizing acc with
  | slnil =>
    have h : acc≤cap := by simpa using bounded
    simp [smallSubsets,h]
  | @cons ys xs a sub ih =>
    obtain ⟨_,hs⟩ := List.pairwise_cons.mp sorted
    cases ys with
    | nil =>
      have h : acc≤cap := by simpa using bounded
      simp [smallSubsets,h]
    | cons p ps =>
      have low := lower_product_of_sorted (List.Sublist.cons a sub) sorted
      have noPrune : ¬cap<acc*((a::xs).take (ps.length+1)).prod :=
        not_lt_of_ge ((Nat.mul_le_mul_left acc low).trans bounded)
      rw [List.length_cons,smallSubsets,if_neg noPrune]
      exact List.mem_append.mpr (Or.inr (ih hs acc bounded))
  | cons_cons a sub ih =>
    obtain ⟨_,hs⟩ := List.pairwise_cons.mp sorted
    have low := lower_product_of_sorted (List.Sublist.cons_cons a sub) sorted
    have noPrune : ¬cap<acc*((a::_).take (_+1)).prod :=
      not_lt_of_ge ((Nat.mul_le_mul_left acc low).trans bounded)
    rw [List.length_cons,smallSubsets,if_neg noPrune]
    apply List.mem_append.mpr
    left
    exact List.mem_map.mpr ⟨_,ih hs (acc*a) (by simpa only [List.prod_cons,←Nat.mul_assoc] using bounded),rfl⟩

#print axioms smallSubsets_complete
end WilsonCRT
#print "W9061635_GENERIC_AUDIT_fa00c72e42a6a548354abb9670e46835"
#print axioms _root_.WilsonCRT.smallSubsets_complete
