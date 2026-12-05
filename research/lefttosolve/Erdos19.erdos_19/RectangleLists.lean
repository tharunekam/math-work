import Mathlib

open Finset

namespace W64.PairPalette

/-- Four edges of a rectangle can be colored from arbitrary two-element
or larger lists. Opposite edges may have a common color. -/
theorem color_rectangle_lists {K : Type*} [DecidableEq K] (A B C D : Finset K)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (hc : 2 ≤ C.card) (hd : 2 ≤ D.card) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a := by
  classical
  have avoid (S : Finset K) (two : 2 ≤ S.card) (k : K) : ∃ x ∈ S, x ≠ k := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
    by_cases same : x = k
    · exact ⟨y,hy,fun eqn => ne (same.trans eqn.symm)⟩
    · exact ⟨x,hx,same⟩
  by_cases meet : (B ∩ D).Nonempty
  · obtain ⟨k,hk⟩ := meet
    obtain ⟨a,aa,ak⟩ := avoid A ha k
    obtain ⟨c,cc,ck⟩ := avoid C hc k
    exact ⟨a,aa,k,(mem_inter.mp hk).1,c,cc,k,(mem_inter.mp hk).2,ak,ck.symm,ck,ak.symm⟩
  · obtain ⟨a,aa⟩ := card_pos.mp (show 0 < A.card by omega)
    by_cases ab : a ∈ B
    · have ad : a ∉ D := fun h => meet ⟨a,mem_inter.mpr ⟨ab,h⟩⟩
      obtain ⟨b,bb,ba⟩ := avoid B hb a
      obtain ⟨c,cc,cb⟩ := avoid C hc b
      obtain ⟨d,dd,dc⟩ := avoid D hd c
      exact ⟨a,aa,b,bb,c,cc,d,dd,ba.symm,cb.symm,dc.symm,fun eqn => ad (eqn ▸ dd)⟩
    · obtain ⟨d,dd,da⟩ := avoid D hd a
      obtain ⟨c,cc,cd⟩ := avoid C hc d
      obtain ⟨b,bb,bc⟩ := avoid B hb c
      exact ⟨a,aa,b,bb,c,cc,d,dd,fun eqn => ab (eqn ▸ bb),bc,cd,da⟩

end W64.PairPalette
