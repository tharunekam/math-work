import Mathlib

/-!
# The leave graph of an eleven-point partial Steiner triple system

Counting other vertices through a fixed point gives pair-degree plus twice
triple-degree equal to ten. Summing in the other order gives 55 incidence
pairs. Both counts apply to every pair-covering linear family of pairs and triples.
-/
namespace E19Density
open Finset
abbrev Point := Fin 11
abbrev Block := Finset Point
abbrev Family := Finset Block
def atPoint (F : Family) (v : Point) := F.filter (fun a => v ∈ a)
def layer (L : Family) (k : Nat) := L.filter (fun a => a.card = k)
abbrev Linear (L : Family) := ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
abbrev Covers (L : Family) := ∀ v w : Point, v ≠ w → ∃ a ∈ L, v ∈ a ∧ w ∈ a

theorem degree_sum (F : Family) :
    (∑ v : Point, (atPoint F v).card) = ∑ a ∈ F, a.card := by
  classical
  calc
    _ = ∑ v : Point, ∑ a ∈ F, if v ∈ a then (1:Nat) else 0 := by
      simp only [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,atPoint]
    _ = ∑ a ∈ F, ∑ v : Point, if v ∈ a then (1:Nat) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      simp [← Finset.sum_filter]

theorem weighted_at (L : Family) (lin : Linear L) (cover : Covers L) (v : Point) :
    (∑ a ∈ atPoint L v, (a.card - 1)) = 10 := by
  classical
  have dis : Set.PairwiseDisjoint (↑(atPoint L v) : Set Block) (fun a => a.erase v) := by
    intro a ha b hb ne
    have A := Finset.mem_filter.mp (show a ∈ atPoint L v from ha)
    have B := Finset.mem_filter.mp (show b ∈ atPoint L v from hb)
    exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_erase.mp hx).1
      (Finset.card_le_one.mp (lin a A.1 b B.1 ne) _ (Finset.mem_inter.mpr
        ⟨(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hy).2⟩) _ (Finset.mem_inter.mpr ⟨A.2,B.2⟩))
  have partition : (atPoint L v).biUnion (fun a => a.erase v) = (univ.erase v) := by
    ext w
    constructor
    · intro h
      obtain ⟨a,_,hw⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,Finset.mem_univ _⟩
    · intro h
      have ne := (Finset.mem_erase.mp h).1
      obtain ⟨a,hL,hv,hw⟩ := cover v w ne.symm
      exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨hL,hv⟩,Finset.mem_erase.mpr ⟨ne,hw⟩⟩
  calc
    _ = ∑ a ∈ atPoint L v, (a.erase v).card := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2).symm
    _ = ((atPoint L v).biUnion fun a => a.erase v).card := (Finset.card_biUnion dis).symm
    _ = 10 := by rw [partition]; simp

private theorem filter_layer_eq (L : Family) (k : Nat) (v : Point) :
    (atPoint L v).filter (fun a => a.card = k) = atPoint (layer L k) v := by
  ext a
  simp only [atPoint,layer,Finset.mem_filter]
  tauto

theorem local_balance (L : Family) (lin : Linear L) (cover : Covers L)
    (rank : ∀ a ∈ L, a.card = 2 ∨ a.card = 3) (v : Point) :
    (atPoint (layer L 2) v).card + 2 * (atPoint (layer L 3) v).card = 10 := by
  classical
  have equal : (∑ a ∈ atPoint L v, (a.card - 1)) =
      ∑ a ∈ atPoint L v, ((if a.card = 2 then 1 else 0) + (if a.card = 3 then 2 else 0)) := by
    apply Finset.sum_congr rfl
    intro a ha
    rcases rank a (Finset.mem_filter.mp ha).1 with h | h <;> simp [h]
  rw [Finset.sum_add_distrib] at equal
  simp only [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,filter_layer_eq] at equal
  have balance := weighted_at L lin cover v
  omega

theorem total_at_layer (L : Family) (k : Nat) :
    (∑ v : Point, (atPoint (layer L k) v).card) = (layer L k).card*k := by
  rw [degree_sum]
  calc
    _ = ∑ _a ∈ layer L k, k := Finset.sum_congr rfl (fun _a ha => (Finset.mem_filter.mp ha).2)
    _ = _ := by simp

theorem global_balance (L : Family) (lin : Linear L) (cover : Covers L)
    (rank : ∀ a ∈ L, a.card = 2 ∨ a.card = 3) :
    (layer L 2).card + 3*(layer L 3).card = 55 := by
  have sums := Finset.sum_congr (s₁ := (Finset.univ : Finset Point)) rfl
    (fun v _ => local_balance L lin cover rank v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,total_at_layer,total_at_layer] at sums
  simp at sums
  omega

#print axioms global_balance
end E19Density
