import SpokeSplit
import CrossingRepetition
import PairAssembly
import PaletteTransversals

open Finset

namespace W64.PairPalette

/-- An arbitrary family of up to n−1 pair supports extends an injective
heavy coloring when n≥8. In the last case two disjoint pairs may reuse one
color. The list representatives need no external bipartite coloring theorem. -/
theorem color_near_full_pairs {n : ℕ} (P H : Finset (Finset (Fin n)))
    (hn : 8 ≤ n) (few : P.card + 1 ≤ n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n)))) :
    ∃ d : Finset (Fin n) → Fin n, (∀ A ∈ H, d A = c A) ∧
      ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).Nonempty → d a ≠ d b := by
  classical
  by_cases small : P.card + 2 ≤ n
  · obtain ⟨d,keep,_,good⟩ := color_sparse_supports P H (by omega) small pair large linear c inj
    exact ⟨d,keep,good⟩
  have count : P.card + 1 = n := by omega
  let L := supportList H c
  have assemble (g : Finset (Fin n) → Fin n) (listed : ∀ e ∈ P, g e ∈ L e)
      (proper : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a ∩ b).Nonempty → g a ≠ g b) :=
    assemble_listed_pairs P H c pair large inj g listed proper
  by_cases enough : P.card ≤ (P.biUnion L).card
  · have sdr := distinct_pair_colors_of_hall P H c (by
      intro F sub
      by_cases same : F = P
      · exact same ▸ enough
      · have less := lt_of_le_of_ne (card_le_card sub) (fun h => same (eq_of_subset_of_card_le sub h.ge))
        exact pair_lists_hall_two P H (by omega) pair large linear c inj F sub (by omega))
    obtain ⟨g,listed,proper⟩ := total_listed_of_sdr P H c sdr
    exact assemble g listed proper
  have sparse (e) (he : e ∈ P) (B) (hB : B ∈ H) : (e ∩ B).card ≤ 1 := by
    apply linear e (mem_union_left H he) B (mem_union_right P hB)
    intro eqn
    have p := pair e he
    have b := large B hB
    rw [eqn] at p
    omega
  have available := card_sdiff_add_card_eq_card (subset_univ (P.biUnion L))
  simp only [card_univ,Fintype.card_fin] at available
  have missing : 2 ≤ ((univ : Finset (Fin n)) \ P.biUnion L).card := by omega
  have positive : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨B,uniq,member,meets,cap⟩ := missing_colors_transversals P H c positive inj sparse missing
  have hit (i : Fin 2) (e) (he : e ∈ P) : (e ∩ B i).card = 1 := by
    have pos := card_pos.mpr (meets e he i)
    have le := cap e he i
    omega
  have different : B 0 ≠ B 1 := fun eqn => (by decide : (0 : Fin 2) ≠ 1) (uniq eqn)
  by_cases spoke : ∃ e ∈ P, exteriorSpoke (B 0) (B 1) e
  · obtain ⟨g,listed,proper⟩ := color_spoke_split P H c hn count pair large linear inj (member 0)
      (member 1) different (hit 0) (hit 1) spoke
    exact assemble g listed proper
  · have cross (e) (he : e ∈ P) : crossing (B 0) (B 1) e :=
      (two_transversal_pair (pair e he) (hit 0 e he) (hit 1 e he)).resolve_right
        (fun hs => spoke ⟨e,he,hs⟩)
    obtain ⟨g,listed,proper⟩ := color_deficient_crossing_pairs P H hn count pair large linear c inj
      (member 0) (member 1) cross (by exact Nat.lt_of_not_ge enough)
    exact assemble g listed proper

end W64.PairPalette
