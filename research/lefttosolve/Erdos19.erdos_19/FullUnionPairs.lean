import MatchingColor
import PairAssembly
import SharpGlobalHall

open Finset

namespace W64.PairPalette

/-- With n pairs, full list union suffices. If distinct representatives
fail, a violating subfamily misses at most one edge. A color outside its
union occurs on that one edge, which can be colored separately. -/
theorem color_full_union_pairs {n : ℕ} (P H : Finset (Finset (Fin n)))
    (hn : 8 ≤ n) (count : P.card = n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (full : P.biUnion (supportList H c) = univ) :
    ∃ d : Finset (Fin n) → Fin n, (∀ A ∈ H, d A = c A) ∧
      ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).Nonempty → d a ≠ d b := by
  classical
  by_cases hall : ∀ F, F ⊆ P → F.card ≤ (F.biUnion (supportList H c)).card
  · obtain ⟨g, listed, proper⟩ :=
      total_listed_of_sdr P H c (distinct_pair_colors_of_hall P H c hall)
    exact assemble_listed_pairs P H c pair large inj g listed proper
  push Not at hall
  obtain ⟨F, sub, deficit⟩ := hall
  have size := card_le_card sub
  have almost : ¬ F.card + 2 ≤ n := fun few =>
    (not_le_of_gt deficit) (pair_lists_hall_two P H (by omega) pair large linear c inj F sub few)
  have rem : (P \ F).card ≤ 1 := by
    have total := card_sdiff_add_card_eq_card sub
    omega
  have missing : (F.biUnion (supportList H c)).card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, ku, absent⟩ := exists_mem_notMem_of_card_lt_card missing
  have occurs : k ∈ P.biUnion (supportList H c) := full.symm ▸ ku
  obtain ⟨e, ep, ke⟩ := mem_biUnion.mp occurs
  have outside (a) (ha : a ∈ P) (ka : k ∈ supportList H c a) : a ∈ P \ F := by
    exact mem_sdiff.mpr ⟨ha, fun af => absent (mem_biUnion.mpr ⟨a,af,ka⟩)⟩
  apply color_of_matching_color P H hn pair large linear c inj k
  · intro a ha ka b hb kb ne
    exact (ne (card_le_one.mp rem a (outside a ha ka) b (outside b hb kb))).elim
  · have subErase : P.filter (fun a => k ∉ supportList H c a) ⊆ P.erase e := by
      intro a ha
      obtain ⟨ap, ak⟩ := mem_filter.mp ha
      exact mem_erase.mpr ⟨fun eqn => ak (eqn.symm ▸ ke), ap⟩
    have bound := card_le_card subErase
    rw [card_erase_of_mem ep] at bound
    omega

end W64.PairPalette
