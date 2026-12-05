import OneBlockerPrivatePalette
import CrossPalette
import SharePairColor

namespace W64.PairPalette

open Finset

/-- On a pair meeting the transversal at a center of degree at most three,
the size of its list dominates both endpoint degrees. -/
theorem one_blocker_low_center {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (B : Finset (Fin n)) (hB : B ∈ H)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (bip : ∀ e ∈ P, (e ∩ B).card = 1) {u v : Fin n}
    (uB : u ∈ B) (vB : v ∉ B) (hp : ({u,v} : Finset (Fin n)) ∈ P)
    (low : (P.filter fun a => u ∈ a).card ≤ 3) :
    max (P.filter fun a => u ∈ a).card (P.filter fun a => v ∈ a).card ≤
      (supportList H c {u,v}).card := by
  classical
  have ux := heavy_pair_incidence_at_blocker P H pair large linear hB uB
  have vx := heavy_pair_incidence P H pair large linear v
  have sub : P.filter (fun a => v ∈ a) ⊆ B.image (fun w => ({v,w} : Finset (Fin n))) := by
    intro a ha
    obtain ⟨ap, va⟩ := mem_filter.mp ha
    obtain ⟨w, _, rfl⟩ := pair_with_endpoint (pair a ap) va
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (({v,w} : Finset (Fin n)) ∩ B).card by rw [bip _ ap]; decide)
    obtain ⟨ze, zb⟩ := mem_inter.mp hz
    rcases mem_insert.mp ze with h | h
    · exact (vB (h ▸ zb)).elim
    · exact mem_image.mpr ⟨w, (mem_singleton.mp h) ▸ zb,rfl⟩
  have dv := (card_le_card sub).trans card_image_le
  have pU := card_pos.mpr (show (P.filter fun a => u ∈ a).Nonempty from
    ⟨{u,v}, mem_filter.mpr ⟨hp,by simp⟩⟩)
  have pV := card_pos.mpr (show (P.filter fun a => v ∈ a).Nonempty from
    ⟨{u,v}, mem_filter.mpr ⟨hp,by simp⟩⟩)
  have size := large B hB
  have cu : (heavyColors H c u).card ≤ (H.filter fun A => u ∈ A).card := card_image_le
  have cv : (heavyColors H c v).card ≤ (H.filter fun A => v ∈ A).card := card_image_le
  have blocked := card_union_le (heavyColors H c u) (heavyColors H c v)
  have total := card_sdiff_add_card_eq_card (subset_univ (heavyColors H c u ∪ heavyColors H c v))
  simp only [card_univ,Fintype.card_fin] at total
  rw [supportList_pair,pairList]
  apply max_le <;> omega

/-- If a common heavy transversal meets at least n pairs, two disjoint pairs
have a common listed color. High-degree centers are paid for by disjoint
repeated palettes. The remaining graph obeys the incidence counting bound. -/
theorem one_blocker_shared_color {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (B : Finset (Fin n)) (hB : B ∈ H)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (bip : ∀ e ∈ P, (e ∩ B).card = 1) (enough : n ≤ P.card) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ Disjoint a b ∧ (supportList H c a ∩ supportList H c b).Nonempty := by
  classical
  by_contra none
  have noRep (e) (he : e ∈ P) (f) (hf : f ∈ P) (sep : Disjoint e f) :
      Disjoint (supportList H c e) (supportList H c f) := by
    by_contra bad
    have ne : e ≠ f := by
      rintro rfl
      have empty := (disjoint_self_iff_empty e).mp sep
      have two := pair e he
      simp [empty] at two
    exact none ⟨e, he, f, hf, ne, sep, not_disjoint_iff_nonempty_inter.mp bad⟩
  let pencil (u : Fin n) := P.filter fun e => u ∈ e
  let high := B.filter fun u => 4 ≤ (pencil u).card
  let used := high.biUnion (repeatedSpokeColors P H c)
  let removed := high.biUnion pencil
  let Q := P \ removed
  let palette := univ \ insert (c B) used
  have rh : removed ⊆ P := by
    intro e he
    obtain ⟨_, _, hm⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hm).1
  have small : removed.card ≤ used.card := by
    have dis : ((high : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (repeatedSpokeColors P H c) := by
      intro u hu v hv ne
      exact repeated_spoke_colors_disjoint P H c B pair bip noRep
        (mem_filter.mp hu).1 (mem_filter.mp hv).1 ne
    calc
      removed.card ≤ ∑ u ∈ high, (pencil u).card := card_biUnion_le
      _ ≤ ∑ u ∈ high, (repeatedSpokeColors P H c u).card := by
        apply sum_le_sum
        intro u hu
        exact (Nat.le_add_right _ _).trans (high_center_repeated_degree P H c u pair large linear inj (mem_filter.mp hu).2)
      _ = used.card := (card_biUnion dis).symm
  have blocked (e) (he : e ∈ P) : c B ∉ supportList H c e :=
    not_mem_supportList_iff.mpr ⟨B,hB,card_pos.mp (by rw [bip e he]; decide),rfl⟩
  have free : c B ∉ used := by
    intro bad
    obtain ⟨u, _, rep⟩ := mem_biUnion.mp bad
    have two : 2 ≤ ((pencil u).filter fun e => c B ∈ supportList H c e).card := (mem_filter.mp rep).2
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < ((pencil u).filter fun e => c B ∈ supportList H c e).card by omega)
    exact blocked e (mem_filter.mp (mem_filter.mp he).1).1 (mem_filter.mp he).2
  have qP : Q ⊆ P := sdiff_subset
  have within (e) (he : e ∈ Q) : supportList H c e ⊆ palette := by
    intro k hk
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro h
    rcases mem_insert.mp h with eqn | rep
    · exact blocked e (qP he) (eqn ▸ hk)
    · obtain ⟨u,hu,ku⟩ := mem_biUnion.mp rep
      have ue := repeated_spoke_color_exclusive P H c B pair bip noRep (mem_filter.mp hu).1 ku (qP he) hk
      exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨qP he,ue⟩⟩)
  have more : palette.card < Q.card := by
    have pt : Q.card + removed.card = P.card := card_sdiff_add_card_eq_card rh
    have cl : palette.card + (insert (c B) used).card = n := by
      simpa only [card_univ,Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ (insert (c B) used))
    rw [card_insert_of_notMem free] at cl
    omega
  have degree (e) (he : e ∈ Q) (z) (hz : z ∈ e) : (Q.filter fun a => z ∈ a).card ≤ (supportList H c e).card := by
    have ep := qP he
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (e ∩ B).card by rw [bip e ep]; decide)
    obtain ⟨ue, uB⟩ := mem_inter.mp hu
    obtain ⟨v, uv, shape⟩ := pair_with_endpoint (pair e ep) ue
    have ve : v ∈ e := by simp [shape]
    have vB : v ∉ B := fun vb => uv (card_le_one.mp (bip e ep).le u hu v (mem_inter.mpr ⟨ve,vb⟩))
    have low : (pencil u).card ≤ 3 := by
      by_contra! bad
      exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨uB,bad⟩,mem_filter.mpr ⟨ep,ue⟩⟩)
    have bound := one_blocker_low_center P H c B hB pair large linear bip uB vB (shape ▸ ep) low
    have sub : Q.filter (fun a => z ∈ a) ⊆ P.filter (fun a => z ∈ a) :=
      fun a h => mem_filter.mpr ⟨qP (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    apply (card_le_card sub).trans
    rw [shape] at hz ⊢
    rcases mem_insert.mp hz with h | h
    · rw [h]
      exact (le_max_left _ _).trans bound
    · rw [mem_singleton.mp h]
      exact (le_max_right _ _).trans bound
  obtain ⟨a,ha,b,hb,ne,apart,common⟩ := exists_disjoint_shared_color Q palette (supportList H c) B
    (fun e he => pair e (qP he)) (fun e he => bip e (qP he)) within degree more
  exact none ⟨a,qP ha,b,qP hb,ne,apart,common⟩

end W64.PairPalette
