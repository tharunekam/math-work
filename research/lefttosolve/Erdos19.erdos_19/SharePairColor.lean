import PairIntersections
import StarWeight

namespace W64.PairPalette

open Finset

/-- In a bipartite pair graph, lists large enough at both endpoints force
a shared available color on disjoint edges when edges outnumber colors. -/
theorem exists_disjoint_shared_color {V C : Type*} [DecidableEq V] [DecidableEq C]
    (P : Finset (Finset V)) (palette : Finset C) (L : Finset V → Finset C) (side : Finset V)
    (pair : ∀ A ∈ P, A.card = 2) (bip : ∀ A ∈ P, (A ∩ side).card = 1)
    (within : ∀ A ∈ P, L A ⊆ palette)
    (degree : ∀ A ∈ P, ∀ u ∈ A, (P.filter fun q => u ∈ q).card ≤ (L A).card)
    (more : palette.card < P.card) :
    ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Disjoint A B ∧ (L A ∩ L B).Nonempty := by
  classical
  have positive (A) (ha : A ∈ P) : (L A).Nonempty := by
    have pos : 0 < A.card := by rw [pair A ha]; decide
    obtain ⟨u, hu⟩ := card_pos.mp pos
    have count : 0 < (P.filter fun q => u ∈ q).card := card_pos.mpr ⟨A, mem_filter.mpr ⟨ha, hu⟩⟩
    exact card_pos.mp (count.trans_le (degree A ha u hu))
  have opposite (u v : V) (ne : u ≠ v) (inP : {u,v} ∈ P) :
      (u ∈ side ∨ v ∈ side) ∧ ¬(u ∈ side ∧ v ∈ side) := by
    have rank := bip {u,v} inP
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (({u,v} : Finset V) ∩ side).card by omega)
    obtain ⟨pe, ps⟩ := mem_inter.mp hp
    constructor
    · rcases mem_insert.mp pe with h | h
      · exact Or.inl (h ▸ ps)
      · exact Or.inr ((mem_singleton.mp h) ▸ ps)
    · rintro ⟨hu, hv⟩
      exact ne (card_le_one.mp rank.le u (mem_inter.mpr ⟨by simp, hu⟩)
        v (mem_inter.mpr ⟨by simp, hv⟩))
  by_contra bad
  apply more.not_ge
  apply list_incidence_count P palette L positive within
  intro A ha k hk
  let F := P.filter fun q => k ∈ L q
  have af : A ∈ F := mem_filter.mpr ⟨ha, hk⟩
  have sub : F ⊆ P := fun _ h => (mem_filter.mp h).1
  rcases pair_intersection_trichotomy F ⟨A, af⟩ (fun q hq => pair q (sub hq)) with
    ⟨e, he, f, hf, ne, dis⟩ | ⟨u, atU⟩ | ⟨u, v, w, uv, uw, vw, huv, hvw, huw⟩
  · exact (bad ⟨e, sub he, f, sub hf, ne, dis,
      k, mem_inter.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp hf).2⟩⟩).elim
  · have allAt : F ⊆ P.filter (fun q => u ∈ q) := fun q hq => mem_filter.mpr ⟨sub hq, atU q hq⟩
    exact (card_le_card allAt).trans (degree A ha u (atU A af))
  · have p := opposite u v uv (sub huv)
    have q := opposite v w vw (sub hvw)
    have r := opposite u w uw (sub huw)
    tauto

end W64.PairPalette
