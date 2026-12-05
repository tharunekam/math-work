import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace ClosedPlaneCounts
open Finset

/-- Blocks of common size m inside F that intersect only in a fixed core
of size k contribute m-k separate points each outside that core. -/
theorem lower_bound {S I : Type*} [DecidableEq S] [Fintype I]
    (core F : Finset S) (block : I → Finset S) (m : Nat)
    (coreF : core ⊆ F) (inside : ∀ i, block i ⊆ F)
    (shared : ∀ i, core ⊆ block i) (size : ∀ i, (block i).card = m)
    (outside : ∀ i j x, x ∈ block i → x ∈ block j → x ∉ core → i = j) :
    core.card + Fintype.card I * (m - core.card) ≤ F.card := by
  classical
  let part (i : I) := block i \ core
  have disj : ((univ : Finset I) : Set I).PairwiseDisjoint part := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hi hj
    exact ne (outside i j x (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 (mem_sdiff.mp hi).2)
  have sub : univ.biUnion part ⊆ F \ core := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨inside i (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
  have cardPart (i : I) : (part i).card = m - core.card := by
    have h := card_sdiff_add_card_eq_card (shared i)
    rw [size i] at h
    dsimp [part]
    omega
  have bound := card_le_card sub
  rw [card_biUnion disj] at bound
  simp only [cardPart, sum_const, card_univ, Nat.nsmul_eq_mul] at bound
  have h := card_sdiff_add_card_eq_card coreF
  omega

/-- Each point off x in F lies in one of a family of lines whose
cardinalities outside x are bounded by k-1. Overlaps would only lower
the sum, so an injection into t exterior planes suffices. -/
theorem upper_bound {S I J : Type*} [DecidableEq S] [Fintype I] [Fintype J]
    (x : S) (F : Finset S) (line : I → Finset S) (d : Nat)
    (hx : x ∈ F) (cover : F.erase x ⊆ univ.biUnion (fun i => (line i).erase x))
    (size : ∀ i, ((line i).erase x).card = d) (f : I → J) (inj : Function.Injective f) :
    F.card ≤ 1 + d * Fintype.card J := by
  classical
  have small := (card_le_card cover).trans (card_biUnion_le)
  simp only [size, sum_const, card_univ, Nat.nsmul_eq_mul] at small
  have inc := Nat.mul_le_mul_right d (Fintype.card_le_of_injective f inj)
  have he := card_erase_add_one (s := F) hx
  rw [Nat.mul_comm d (Fintype.card J)]
  omega

theorem parameters_133 (f : Nat) (lower : 3+6*(13-3) ≤ f)
    (upper : f ≤ 1+(3-1)*13) : False := by omega

theorem parameters_2187 (f : Nat) (lower : 3+13*(27-3) ≤ f)
    (upper : f ≤ 1+(3-1)*91) : False := by omega

end ClosedPlaneCounts

#print axioms ClosedPlaneCounts.lower_bound
#print axioms ClosedPlaneCounts.upper_bound
#print axioms ClosedPlaneCounts.parameters_133
#print axioms ClosedPlaneCounts.parameters_2187
