import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Union

/-! An odd-set obstruction to coloring a finite linear family. It applies to
arbitrary finite families. Linearity and uniform block size are not needed. -/
namespace E19OddSet
open Finset
variable {V : Type*} [DecidableEq V]

def weight (S e : Finset V) : ℕ := (e ∩ S).card / 2

theorem one_color (S : Finset V) (C : Finset (Finset V))
    (matching : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint a b) :
    ∑ e ∈ C, weight S e ≤ S.card / 2 := by
  classical
  have dis : (C : Set (Finset V)).PairwiseDisjoint (fun e => e ∩ S) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro x xa xb
    exact Finset.disjoint_left.mp (matching a ha b hb ne)
      (Finset.mem_inter.mp xa).1 (Finset.mem_inter.mp xb).1
  have sub : C.biUnion (fun e => e ∩ S) ⊆ S := by
    intro x hx
    obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp he).2
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  calc
    (∑ e ∈ C, weight S e)*2 = ∑ e ∈ C, weight S e*2 := Finset.sum_mul _ _ _
    _ ≤ ∑ e ∈ C, (e ∩ S).card := Finset.sum_le_sum (fun e _ => Nat.div_mul_le_self _ _)
    _ = (C.biUnion (fun e => e ∩ S)).card := (Finset.card_biUnion dis).symm
    _ ≤ S.card := Finset.card_le_card sub

theorem all_colors {k : ℕ} (S : Finset V) (L : Finset (Finset V))
    (color : Finset V → Fin k)
    (proper : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → color a = color b → Disjoint a b) :
    ∑ e ∈ L, weight S e ≤ k * (S.card / 2) := by
  classical
  have per (i : Fin k) :
      ∑ e ∈ L.filter (fun e => color e = i), weight S e ≤ S.card / 2 := by
    apply one_color
    intro a ha b hb ne
    obtain ⟨ha,ca⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,cb⟩ := Finset.mem_filter.mp hb
    exact proper a ha b hb ne (ca.trans cb.symm)
  calc
    ∑ e ∈ L, weight S e =
        ∑ i : Fin k, ∑ e ∈ L.filter (fun e => color e = i), weight S e :=
      (Finset.sum_fiberwise L color (weight S)).symm
    _ ≤ ∑ _i : Fin k, S.card / 2 := Finset.sum_le_sum (fun i _ => per i)
    _ = k * (S.card / 2) := by simp

end E19OddSet
#print axioms E19OddSet.all_colors
