import CriticalHall
import CrossPalette
import SharpGlobalHall
import SharePairColor
import StrictGlobalHall
import TwoBlockerPairs

open Finset

namespace W64.PairPalette

/-- In the deficient n−1 case, crossing pairs can repeat one color on
disjoint edges. Every intersecting pair receives different listed colors. -/
theorem color_deficient_crossing_pairs {n : ℕ} (P H : Finset (Finset (Fin n)))
    (hn : 8 ≤ n) (count : P.card + 1 = n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H)
    (cross : ∀ e ∈ P, crossing B C e)
    (deficit : (P.biUnion (supportList H c)).card < P.card) :
    ∃ g : Finset (Fin n) → Fin n, (∀ e ∈ P, g e ∈ supportList H c e) ∧
      ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).Nonempty → g e ≠ g f := by
  classical
  have hit (e) (he : e ∈ P) : (e ∩ B).Nonempty ∧ (e ∩ C).Nonempty := by
    obtain ⟨u, hu, v, hv, rfl⟩ := cross e he
    exact ⟨⟨u, mem_inter.mpr ⟨by simp, (mem_sdiff.mp hu).1⟩⟩,
      v, mem_inter.mpr ⟨by simp, (mem_sdiff.mp hv).1⟩⟩
  have bip (e) (he : e ∈ P) : (e ∩ B).card = 1 := by
    have thin := pair e he
    have thick := large B hB
    have ne : e ≠ B := by intro eqn; rw [eqn] at thin; omega
    have upper := linear e (mem_union_left _ he) B (mem_union_right _ hB) ne
    have lower := card_pos.mpr (hit e he).1
    omega
  have degree (e) (he : e ∈ P) (z) (hz : z ∈ e) :
      (P.filter (fun a => z ∈ a)).card ≤ (supportList H c e).card := by
    obtain ⟨u, hu, v, hv, rfl⟩ := cross e he
    have bound := crossing_list_ge_degrees P H c pair large linear hB hC
      (fun a ha => (hit a ha).1) (fun a ha => (hit a ha).2) he
      (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
    rcases mem_insert.mp hz with eqn | eqn
    · rw [eqn]
      exact (le_max_left _ _).trans bound
    · rw [mem_singleton.mp eqn]
      exact (le_max_right _ _).trans bound
  obtain ⟨a,ha,b,hb,ne,apart,common⟩ := exists_disjoint_shared_color P
    (P.biUnion (supportList H c)) (supportList H c) B pair bip
    (fun e he _ hk => mem_biUnion.mpr ⟨e,he,hk⟩) degree deficit
  apply color_critical_hall_pair P (supportList H c) ha hb ne apart common deficit
  · intro T sub low
    exact pair_lists_hall_two P H (by omega) pair large linear c inj T sub (by omega)
  · intro T sub nonempty low
    have rb : b ∈ P.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
    have rem : ((P.erase a).erase b).card = P.card - 1 - 1 := by
      rw [card_erase_of_mem rb, card_erase_of_mem ha]
    have contain : T ⊆ P := sub.trans ((erase_subset _ _).trans (erase_subset _ _))
    exact strict_pair_lists_hall_unconditional P H hn pair large linear c inj T contain nonempty (by omega)

end W64.PairPalette
