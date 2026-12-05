import PairIntersections
import TriangleLists
import StarIncidences

namespace W64.PairPalette

open Finset

/-- Colors available on at least two distinct pair supports through the center. -/
def repeatedSpokeColors {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (u : Fin n) : Finset (Fin n) :=
  univ.filter fun k =>
    2 ≤ ((P.filter fun e => u ∈ e).filter fun e => k ∈ supportList H c e).card

/-- For a pencil of at least four pairs, at most one color outside the
center's heavy colors fails to occur on two spokes. Two such exceptions
would both be forbidden at the two outer endpoints of two distinct spokes. -/
theorem high_center_repeated_colors {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (u : Fin n)
    (pair : ∀ e ∈ P, e.card = 2)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (high : 4 ≤ (P.filter fun e => u ∈ e).card) :
    n ≤ (heavyColors H c u).card + 1 + (repeatedSpokeColors P H c u).card := by
  classical
  let Q := P.filter fun e => u ∈ e
  let good (k : Fin n) := Q.filter fun e => k ∈ supportList H c e
  let R := repeatedSpokeColors P H c u
  let U := heavyColors H c u
  let X := (univ : Finset (Fin n)) \ (U ∪ R)
  have few (k : Fin n) (hk : k ∈ X) : (good k).card ≤ 1 := by
    have noRepeat : k ∉ R := fun hr => (mem_sdiff.mp hk).2 (mem_union_right U hr)
    have h : ¬ 2 ≤ (good k).card := fun h => noRepeat (mem_filter.mpr ⟨mem_univ k, h⟩)
    omega
  have off (k : Fin n) (hk : k ∈ X) : k ∉ U :=
    fun hu => (mem_sdiff.mp hk).2 (mem_union_left R hu)
  have unique : X.card ≤ 1 := by
    apply card_le_one.mpr
    intro k hk l hl
    let M := Q \ (good k ∪ good l)
    have small := card_union_le (good k) (good l)
    have inQ : good k ∪ good l ⊆ Q :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have part : M.card + (good k ∪ good l).card = Q.card :=
      card_sdiff_add_card_eq_card inQ
    have K := few k hk
    have L := few l hl
    change 4 ≤ Q.card at high
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp (show 1 < M.card by omega)
    have aq := (mem_sdiff.mp ha).1
    have bq := (mem_sdiff.mp hb).1
    obtain ⟨v, _, av⟩ := pair_with_endpoint (pair a (mem_filter.mp aq).1) (mem_filter.mp aq).2
    obtain ⟨w, _, bw⟩ := pair_with_endpoint (pair b (mem_filter.mp bq).1) (mem_filter.mp bq).2
    have vw : v ≠ w := by
      rintro rfl
      exact ab (av.trans bw.symm)
    have missing {e : Finset (Fin n)} (he : e ∈ M) {z : Fin n} (edge : e = {u,z})
        (i : Fin n) (hi : i ∈ X) (belongs : i = k ∨ i = l) : i ∈ heavyColors H c z := by
      have eqList : supportList H c e = pairList H c u z := by rw [edge, supportList_pair]
      by_contra hz
      have allowed : i ∈ supportList H c e := by
        rw [eqList]
        exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim (off i hi) hz⟩
      have eg : e ∈ good i := mem_filter.mpr ⟨(mem_sdiff.mp he).1, allowed⟩
      apply (mem_sdiff.mp he).2
      rcases belongs with rfl | rfl
      · exact mem_union_left _ eg
      · exact mem_union_right _ eg
    have common := heavyColors_common_le_one H c linear inj vw
    exact card_le_one.mp common k
      (mem_inter.mpr ⟨missing ha av k hk (Or.inl rfl), missing hb bw k hk (Or.inl rfl)⟩)
      l (mem_inter.mpr ⟨missing ha av l hl (Or.inr rfl), missing hb bw l hl (Or.inr rfl)⟩)
  have split : X.card + (U ∪ R).card = n := by
    simpa only [card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ (U ∪ R))
  have size := card_union_le U R
  change n ≤ U.card + 1 + R.card
  omega

/-- The available repeated colors pay the full degree of the center, plus
one additional color for every heavy line through it. -/
theorem high_center_repeated_degree {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (u : Fin n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (high : 4 ≤ (P.filter fun e => u ∈ e).card) :
    (P.filter fun e => u ∈ e).card + (H.filter fun A => u ∈ A).card ≤
      (repeatedSpokeColors P H c u).card := by
  have count := high_center_repeated_colors P H c u pair
    (fun A hA B hB => linear A (mem_union_right P hA) B (mem_union_right P hB)) inj high
  have inc := heavy_pair_incidence P H pair large linear u
  have colors : (heavyColors H c u).card ≤ (H.filter fun A => u ∈ A).card := card_image_le
  omega

/-- If no disjoint pairs share a listed color, every occurrence of a repeated
spoke color lies at the same center on the blocker. -/
theorem repeated_spoke_color_exclusive {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (B : Finset (Fin n))
    (pair : ∀ e ∈ P, e.card = 2) (bip : ∀ e ∈ P, (e ∩ B).card = 1)
    (noRepeat : ∀ e ∈ P, ∀ f ∈ P, Disjoint e f → Disjoint (supportList H c e) (supportList H c f))
    {u k : Fin n} (ub : u ∈ B) (hk : k ∈ repeatedSpokeColors P H c u)
    {e : Finset (Fin n)} (he : e ∈ P) (allowed : k ∈ supportList H c e) : u ∈ e := by
  classical
  let Q := (P.filter fun a => u ∈ a).filter fun a => k ∈ supportList H c a
  have many : 1 < Q.card := (mem_filter.mp hk).2
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp many
  by_contra absent
  have other (f : Finset (Fin n)) (hf : f ∈ Q) : ∃ v, v ∈ e ∧ v ∉ B ∧ f = {u,v} := by
    obtain ⟨fq, fk⟩ := mem_filter.mp hf
    obtain ⟨fp, uf⟩ := mem_filter.mp fq
    obtain ⟨v, uv, fv⟩ := pair_with_endpoint (pair f fp) uf
    have vf : v ∈ f := by rw [fv]; simp
    have outside : v ∉ B := fun vb => uv
      (card_le_one.mp (bip f fp).le u (mem_inter.mpr ⟨uf,ub⟩) v (mem_inter.mpr ⟨vf,vb⟩))
    have meet : (f ∩ e).Nonempty := not_disjoint_iff_nonempty_inter.mp
      (fun sep => disjoint_left.mp (noRepeat f fp e he sep) fk allowed)
    obtain ⟨x, hx⟩ := meet
    obtain ⟨xf, xe⟩ := mem_inter.mp hx
    rw [fv, mem_insert, mem_singleton] at xf
    rcases xf with rfl | rfl
    · exact (absent xe).elim
    · exact ⟨_,xe,outside,fv⟩
  obtain ⟨v, ve, vb, av⟩ := other a ha
  obtain ⟨w, we, wb, bw⟩ := other b hb
  have vw : v ≠ w := by
    rintro rfl
    exact ab (av.trans bw.symm)
  have sub : ({v,w} : Finset (Fin n)) ⊆ e := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨ve,we⟩
  have eqn := eq_of_subset_of_card_le sub (by rw [pair e he, card_pair vw])
  have hit := card_pos.mp (show 0 < (e ∩ B).card by rw [bip e he]; decide)
  obtain ⟨x, hx⟩ := hit
  obtain ⟨xe, xb⟩ := mem_inter.mp hx
  rw [← eqn, mem_insert, mem_singleton] at xe
  exact xe.elim (fun h => vb (h ▸ xb)) (fun h => wb (h ▸ xb))

/-- Different blocker centers have disjoint repeated palettes unless two
disjoint pairs already have a common listed color. -/
theorem repeated_spoke_colors_disjoint {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (B : Finset (Fin n))
    (pair : ∀ e ∈ P, e.card = 2) (bip : ∀ e ∈ P, (e ∩ B).card = 1)
    (noRepeat : ∀ e ∈ P, ∀ f ∈ P, Disjoint e f → Disjoint (supportList H c e) (supportList H c f))
    {u v : Fin n} (ub : u ∈ B) (vb : v ∈ B) (uv : u ≠ v) :
    Disjoint (repeatedSpokeColors P H c u) (repeatedSpokeColors P H c v) := by
  classical
  apply disjoint_left.mpr
  intro k ku kv
  let Q := (P.filter fun a => v ∈ a).filter fun a => k ∈ supportList H c a
  have many : 2 ≤ Q.card := (mem_filter.mp kv).2
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨inQ, ek⟩ := mem_filter.mp he
  obtain ⟨ep, ve⟩ := mem_filter.mp inQ
  have ue := repeated_spoke_color_exclusive P H c B pair bip noRepeat ub ku ep ek
  exact uv (card_le_one.mp (bip e ep).le u (mem_inter.mpr ⟨ue,ub⟩) v (mem_inter.mpr ⟨ve,vb⟩))

end W64.PairPalette
