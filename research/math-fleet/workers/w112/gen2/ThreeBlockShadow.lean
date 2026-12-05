import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! The first 3r colex r-sets are exactly those in [r+2] omitting at least one
of its three greatest elements. All their iterated shadows have the same form. -/
namespace W112.ThreeBlockShadow
open Finset _root_.Colex
open scoped FinsetFamily
abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

private def segment {m : ℕ} (U P : Face m) (s : ℕ) : Family m :=
  (U.powersetCard s).filter (fun t => ¬U \ P ⊆ t)

private theorem subtract_twice {m : ℕ} {U t : Face m} (sub : t⊆U) : U \ (U \ t)=t := by
  ext v
  simp only [Finset.mem_sdiff]
  constructor
  · tauto
  · intro inside
    exact ⟨sub inside,fun h => h.2 inside⟩

private theorem count_segment {m j : ℕ} {U P : Face m} (pu : P⊆U) (fit : j≤U.card) :
    (segment U P (U.card-j)).card + P.card.choose j=U.card.choose j := by
  classical
  let Q := (U.powersetCard j) \ (P.powersetCard j)
  have bij : (segment U P (U.card-j)).card=Q.card := by
    apply Finset.card_bij (fun t _ => U \ t)
    · intro t ht
      obtain ⟨mem,avoid⟩ := Finset.mem_filter.mp ht
      obtain ⟨tu,sz⟩ := Finset.mem_powersetCard.mp mem
      have d : (U \ t).card=j := by rw [Finset.card_sdiff_of_subset tu,sz];omega
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,d⟩,?_⟩
      intro allP
      obtain ⟨x,xup,xt⟩ := Finset.not_subset.mp avoid
      obtain ⟨xu,xp⟩ := Finset.mem_sdiff.mp xup
      exact xp ((Finset.mem_powersetCard.mp allP).1 (Finset.mem_sdiff.mpr ⟨xu,xt⟩))
    · intro s hs t ht eq
      have su := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1
      have tu := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
      have eq' := congrArg (fun a : Face m => U \ a) eq
      simpa only [subtract_twice su,subtract_twice tu] using eq'
    · intro q hq
      obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨qu,dq⟩ := Finset.mem_powersetCard.mp mem
      refine ⟨U \ q,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset,by rw [Finset.card_sdiff_of_subset qu,dq]⟩,?_⟩,subtract_twice qu⟩
      intro cover
      apply no
      refine Finset.mem_powersetCard.mpr ⟨?_,dq⟩
      intro x xq
      by_contra xp
      exact (Finset.mem_sdiff.mp (cover (Finset.mem_sdiff.mpr ⟨qu xq,xp⟩))).2 xq
  have nested : P.powersetCard j ⊆ U.powersetCard j := by
    intro t ht
    obtain ⟨sub,dt⟩ := Finset.mem_powersetCard.mp ht
    exact Finset.mem_powersetCard.mpr ⟨sub.trans pu,dt⟩
  rw [bij,show Q.card=(U.powersetCard j).card-(P.powersetCard j).card from
    Finset.card_sdiff_of_subset nested,Finset.card_powersetCard,Finset.card_powersetCard]
  have le := Finset.card_le_card nested
  simp only [Finset.card_powersetCard] at le
  omega

end W112.ThreeBlockShadow
