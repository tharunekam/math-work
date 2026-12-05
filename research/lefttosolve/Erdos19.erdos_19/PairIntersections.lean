import Mathlib

open Finset

namespace W64.PairPalette

/-- A two-point support with a specified endpoint has exactly one other endpoint. -/
theorem pair_with_endpoint {α : Type*} [DecidableEq α] {B : Finset α} {b : α}
    (rank : B.card = 2) (hb : b ∈ B) : ∃ c, b ≠ c ∧ B = {b,c} := by
  obtain ⟨d,e,de,eqn⟩ := card_eq_two.mp rank
  rw [eqn, mem_insert, mem_singleton] at hb
  rcases hb with h | h
  · subst d
    exact ⟨e,de,eqn⟩
  · subst e
    exact ⟨d,de.symm,eqn.trans (Finset.pair_comm d b)⟩

/-- An intersecting nonempty family of pairs is a star or contains the
three sides of a triangle. The alternative records two disjoint edges
explicitly for families that are not intersecting. -/
theorem pair_intersection_trichotomy {α : Type*} [DecidableEq α] (P : Finset (Finset α))
    (nonempty : P.Nonempty) (pair : ∀ A ∈ P, A.card = 2) :
    (∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Disjoint A B) ∨
      (∃ p, ∀ A ∈ P, p ∈ A) ∨
      (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a,b} ∈ P ∧ {b,c} ∈ P ∧ {a,c} ∈ P) := by
  classical
  by_cases separated : ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Disjoint A B
  · exact Or.inl separated
  right
  by_cases star : ∃ p, ∀ A ∈ P, p ∈ A
  · exact Or.inl star
  right
  have misses (p : α) : ∃ C ∈ P, p ∉ C := by
    by_contra! all
    exact star ⟨p,all⟩
  have other (u v : α) (edge : {u,v} ∈ P) (C : Finset α) (inP : C ∈ P) (miss : u ∉ C) :
      v ∈ C := by
    have unequal : ({u,v} : Finset α) ≠ C := fun eqn => miss (eqn ▸ mem_insert_self u _)
    have meet := not_disjoint_iff_nonempty_inter.mp
      (fun hd => separated ⟨{u,v},edge,C,inP,unequal,hd⟩)
    obtain ⟨w,hw⟩ := meet
    obtain ⟨hwuv,hwC⟩ := mem_inter.mp hw
    rw [mem_insert, mem_singleton] at hwuv
    rcases hwuv with e | e
    · exact (miss (e ▸ hwC)).elim
    · exact e ▸ hwC
  obtain ⟨A,hA⟩ := nonempty
  obtain ⟨a,b,ab,eqA⟩ := card_eq_two.mp (pair A hA)
  have edgeAB : ({a,b} : Finset α) ∈ P := eqA ▸ hA
  obtain ⟨B,hB,missA⟩ := misses a
  have bB := other a b edgeAB B hB missA
  obtain ⟨c,bc,eqB⟩ := pair_with_endpoint (pair B hB) bB
  have ac : a ≠ c := by
    intro e
    apply missA
    rw [eqB,e]
    exact mem_insert_of_mem (mem_singleton_self _)
  have edgeBC : ({b,c} : Finset α) ∈ P := eqB ▸ hB
  obtain ⟨C,hC,missB⟩ := misses b
  have edgeBA : ({b,a} : Finset α) ∈ P := by rw [Finset.pair_comm b a]; exact edgeAB
  have subset : ({a,c} : Finset α) ⊆ C := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨other b a edgeBA C hC missB, other b c edgeBC C hC missB⟩
  have eqC : ({a,c} : Finset α) = C := eq_of_subset_of_card_le subset (by
    rw [card_pair ac, pair C hC])
  exact ⟨a,b,c,ab,ac,bc,edgeAB,edgeBC,eqC.symm ▸ hC⟩

end W64.PairPalette
