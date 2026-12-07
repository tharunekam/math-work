import FleetHelpers.BlowupDensity
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic

namespace FleetHelpers.UnequalJoin

open Finset

variable {m n r k l : ℕ}

def missing (r : ℕ) (H : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n))) :
    Finset (Finset (Fin m ⊕ Fin n)) :=
  ((univ.powersetCard r \ H).image (fun e => e.map Function.Embedding.inl)) ∪
  ((univ.powersetCard r \ G).image (fun e => e.map Function.Embedding.inr))

def joinFamily (r : ℕ) (H : Finset (Finset (Fin m))) (G : Finset (Finset (Fin n))) :
    Finset (Finset (Fin m ⊕ Fin n)) := univ.powersetCard r \ missing r H G

theorem free {H : Finset (Finset (Fin m))} {G : Finset (Finset (Fin n))}
    (hH : ¬ H.ContainsCompleteHypergraph r k) (hG : ¬ G.ContainsCompleteHypergraph r l) :
    ¬ (joinFamily r H G).ContainsCompleteHypergraph r (k + l - 1) := by
  classical
  rintro ⟨S,hS,full⟩
  have splits : S.toLeft.card + S.toRight.card = S.card := card_toLeft_add_card_toRight
  by_cases left : k ≤ S.toLeft.card
  · obtain ⟨T,hT,card⟩ := exists_subset_card_eq left
    apply hH
    refine ⟨T,card,?_⟩
    intro e he
    obtain ⟨sub,size⟩ := mem_powersetCard.mp he
    have inner : e.map Function.Embedding.inl ⊆ S :=
      map_inl_subset_iff_subset_toLeft.mpr (sub.trans hT)
    have found := full (mem_powersetCard.mpr ⟨inner,(card_map _).trans size⟩)
    by_contra absent
    apply (mem_sdiff.mp found).2
    exact mem_union_left _ (mem_image.mpr ⟨e,mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,absent⟩,rfl⟩)
  · have right : l ≤ S.toRight.card := by omega
    obtain ⟨T,hT,card⟩ := exists_subset_card_eq right
    apply hG
    refine ⟨T,card,?_⟩
    intro e he
    obtain ⟨sub,size⟩ := mem_powersetCard.mp he
    have inner : e.map Function.Embedding.inr ⊆ S :=
      map_inr_subset_iff_subset_toRight.mpr (sub.trans hT)
    have found := full (mem_powersetCard.mpr ⟨inner,(card_map _).trans size⟩)
    by_contra absent
    apply (mem_sdiff.mp found).2
    exact mem_union_right _ (mem_image.mpr ⟨e,mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,absent⟩,rfl⟩)

/-- The two parts may have different orders and different forbidden clique sizes. -/
theorem finite (hm : r ≤ k) (hn : r ≤ l) :
    (m+n).choose r - Hypergraph.cliqueExtremalNumber (m+n) r (k+l-1) ≤
    (m.choose r - Hypergraph.cliqueExtremalNumber m r k) +
    (n.choose r - Hypergraph.cliqueExtremalNumber n r l) := by
  classical
  obtain ⟨H,hu,hf,hc⟩ := exists_cliqueExtremalNumber_family m hm
  obtain ⟨G,gu,gf,gc⟩ := exists_cliqueExtremalNumber_family n hn
  have hsub : H ⊆ (univ : Finset (Fin m)).powersetCard r := fun e he =>
    mem_powersetCard.mpr ⟨subset_univ _,hu e he⟩
  have gsub : G ⊆ (univ : Finset (Fin n)).powersetCard r := fun e he =>
    mem_powersetCard.mpr ⟨subset_univ _,gu e he⟩
  have mc : (missing r H G).card ≤ (m.choose r-H.card)+(n.choose r-G.card) := calc
    _ ≤ _ := card_union_le _ _
    _ ≤ ((univ.powersetCard r) \ H).card + ((univ.powersetCard r) \ G).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp [card_sdiff_of_subset hsub,card_sdiff_of_subset gsub]
  have ss : missing r H G ⊆ (univ : Finset (Fin m ⊕ Fin n)).powersetCard r := by
    intro e he
    rcases mem_union.mp he with h | h
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans
        (mem_powersetCard.mp (mem_sdiff.mp hf).1).2⟩
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans
        (mem_powersetCard.mp (mem_sdiff.mp hf).1).2⟩
  have unif : (joinFamily r H G).IsUniform r := fun e he =>
    (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have max := Blowup.card_le_extremal_of_equiv finSumFinEquiv _ unif (free hf gf)
  have total := card_sdiff_add_card_eq_card ss
  change (joinFamily r H G).card + (missing r H G).card = _ at total
  simp only [card_powersetCard,card_univ,Fintype.card_sum,Fintype.card_fin] at total
  rw [hc,gc] at mc
  omega

end FleetHelpers.UnequalJoin
