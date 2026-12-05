import OneRepeatedColor

open Finset

namespace W64.PairPalette

/-- In a family minimally deficient by one color, delete two disjoint edges.
If every nonempty proper subfamily of the remainder has strict Hall slack,
the two deleted edges can share a color. In the tight case their two
one-edge extensions force the same additional color. -/
theorem color_critical_hall_pair {V C : Type*} [DecidableEq V] [DecidableEq C]
    (P : Finset (Finset V)) (L : Finset V → Finset C) {a b : Finset V}
    (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b) (apart : Disjoint a b)
    (common : (L a ∩ L b).Nonempty) (deficient : (P.biUnion L).card < P.card)
    (hall : ∀ T ⊆ P, T.card < P.card → T.card ≤ (T.biUnion L).card)
    (strict : ∀ T ⊆ (P.erase a).erase b, T.Nonempty →
      T.card < ((P.erase a).erase b).card → T.card < (T.biUnion L).card) :
    ∃ g : Finset V → C, (∀ e ∈ P, g e ∈ L e) ∧
      ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).Nonempty → g e ≠ g f := by
  classical
  let S := (P.erase a).erase b
  let U := S.biUnion L
  let Q := P.biUnion L
  have sub : S ⊆ P := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
  have sa : a ∉ S := fun h => notMem_erase _ _ (mem_of_mem_erase h)
  have sb : b ∉ S := notMem_erase _ _
  have sc : S.card + 2 = P.card := by
    have b' : b ∈ P.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
    change ((P.erase a).erase b).card + 2 = P.card
    rw [card_erase_of_mem b',card_erase_of_mem ha]
    have two := one_lt_card.mpr ⟨a,ha,b,hb,ne⟩
    omega
  have small : ∀ T ⊆ S, T.card ≤ (T.biUnion L).card := by
    intro T hs
    apply hall T (hs.trans sub)
    have count := card_le_card hs
    omega
  by_cases room : S.card < U.card
  · obtain ⟨k,hk⟩ := common
    obtain ⟨ka,kb⟩ := mem_inter.mp hk
    apply repeat_on_disjoint_pair P L k apart ka kb small
    intro T hT hit
    have occupied : T.Nonempty := by
      obtain ⟨e,he,_⟩ := mem_biUnion.mp hit
      exact ⟨e,he⟩
    by_cases eqn : T = S
    · exact eqn ▸ room
    · apply strict T hT occupied
      exact lt_of_le_of_ne (card_le_card hT) (fun h => eqn (eq_of_subset_of_card_le hT h.ge))
  · have weak : S.card ≤ U.card := small S (fun _ h => h)
    have tight : S.card = U.card := by omega
    have subset : U ⊆ Q := by
      intro k hk
      obtain ⟨e,he,h⟩ := mem_biUnion.mp hk
      exact mem_biUnion.mpr ⟨e,sub he,h⟩
    have cut : (Q \ U).card ≤ 1 := by
      have counts := card_sdiff_add_card_eq_card subset
      change Q.card < P.card at deficient
      omega
    have extra (e : Finset V) (he : e ∈ P) (out : e ∉ S) : ∃ k ∈ L e, k ∉ U := by
      have inc : insert e S ⊆ P := insert_subset_iff.mpr ⟨he, sub⟩
      have lim : (insert e S).card < P.card := by rw [card_insert_of_notMem out]; omega
      have expanded := hall (insert e S) inc lim
      rw [card_insert_of_notMem out, biUnion_insert] at expanded
      by_contra! none
      have contained : L e ⊆ U := fun k h => none k h
      change S.card + 1 ≤ (L e ∪ U).card at expanded
      rw [union_eq_right.mpr contained] at expanded
      omega
    obtain ⟨k,ka,kout⟩ := extra a ha sa
    obtain ⟨j,jb,jout⟩ := extra b hb sb
    have eqn : k = j := card_le_one.mp cut k
      (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a,ha,ka⟩,kout⟩) j
      (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨b,hb,jb⟩,jout⟩)
    apply repeat_on_disjoint_pair P L k apart ka (eqn ▸ jb) small
    intro T hT hit
    obtain ⟨e,he,inside⟩ := mem_biUnion.mp hit
    exact (kout (mem_biUnion.mpr ⟨e,hT he,inside⟩)).elim

end W64.PairPalette
