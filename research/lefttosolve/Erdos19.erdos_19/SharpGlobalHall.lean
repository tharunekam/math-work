import GlobalHall
import PaletteTransversals
import ThreeBlockers
import FourTransversals

open Finset

namespace W64.PairPalette

/-- The two largest subfamily sizes in the sharp Hall range. Four heavy
transversals force at most three edges, and three transversals omit three
possible representatives on the ground set. -/
private theorem sharp_disjoint_hall {n : ℕ} (F H : Finset (Finset (Fin n)))
    (hn : 7 ≤ n) (near : n < F.card + 4) (few : F.card + 2 ≤ n)
    (pair : ∀ e ∈ F, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linH : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (sparse : ∀ e ∈ F, ∀ A ∈ H, (e ∩ A).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    {a b : Finset (Fin n)} (ha : a ∈ F) (hb : b ∈ F) (apart : Disjoint a b) :
    F.card ≤ (F.biUnion (supportList H c)).card := by
  classical
  let U := F.biUnion (supportList H c)
  let missing := (univ : Finset (Fin n)) \ U
  have total : missing.card + U.card = n := by
    simpa only [missing, card_univ, Fintype.card_fin] using
      card_sdiff_add_card_eq_card (subset_univ U)
  change F.card ≤ U.card
  by_contra bad
  by_cases room : F.card + 3 ≤ n
  · have four : 4 ≤ missing.card := by omega
    obtain ⟨B, distinct, member, meets, cap⟩ :=
      missing_colors_transversals F H c ⟨a,ha⟩ inj sparse four
    have bound := four_transversals_bound F B pair
      (fun i j ij => linH _ (member i) _ (member j) (fun eqn => ij (distinct eqn)))
      meets cap ha hb apart
    omega
  · have three : 3 ≤ missing.card := by omega
    obtain ⟨B, distinct, member, meets, cap⟩ :=
      missing_colors_transversals F H c ⟨a,ha⟩ inj sparse three
    have linear (i j : Fin 3) (ij : i ≠ j) : (B i ∩ B j).card ≤ 1 :=
      linH _ (member i) _ (member j) (fun eqn => ij (distinct eqn))
    have exactHit (i : Fin 3) (e) (he : e ∈ F) : (e ∩ B i).card = 1 := by
      have positive := card_pos.mpr (meets e he i)
      have one := cap e he i
      omega
    have bound := three_heavy_blockers_bound F (B 0) (B 1) (B 2) pair
      (large _ (member 0)) (large _ (member 1)) (large _ (member 2))
      (linear 0 1 (by decide)) (linear 0 2 (by decide)) (linear 1 2 (by decide))
      (exactHit 0) (exactHit 1) (exactHit 2)
    omega

/-- At most n−2 pair supports have a system of distinct representatives
from their support lists whenever n≥7 and the heavy colors are injective. -/
theorem pair_lists_hall_two {n : ℕ} (P H : Finset (Finset (Fin n))) (hn : 7 ≤ n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (F : Finset (Finset (Fin n))) (sub : F ⊆ P) (few : F.card + 2 ≤ n) :
    F.card ≤ (F.biUnion (supportList H c)).card := by
  by_cases small : F.card + 4 ≤ n
  · exact pair_lists_hall_four P H c pair large linear inj F sub small
  apply pair_lists_hall_from_disjoint P H c pair large linear inj F sub (by omega)
  intro a ha b hb _ apart
  apply sharp_disjoint_hall F H hn (by omega) few (fun e he => pair e (sub he)) large
    (fun A hA B hB => linear A (mem_union_right _ hA) B (mem_union_right _ hB)) ?_ c inj ha hb apart
  intro e he A hA
  apply linear e (mem_union_left _ (sub he)) A (mem_union_right _ hA)
  intro same
  have pe := pair e (sub he)
  have big := large A hA
  rw [same] at pe
  omega

/-- Preserve the heavy colors and choose pair colors that are all
different. Distinct intersecting supports receive different colors. -/
theorem color_sparse_supports {n : ℕ} (P H : Finset (Finset (Fin n)))
    (hn : 7 ≤ n) (few : P.card + 2 ≤ n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n)))) :
    ∃ d : Finset (Fin n) → Fin n, (∀ A ∈ H, d A = c A) ∧
      Set.InjOn d (P : Set (Finset (Fin n))) ∧
      ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).Nonempty → d a ≠ d b := by
  classical
  obtain ⟨f, distinct, listed⟩ := distinct_pair_colors_of_hall P H c (by
    intro F sub
    have small := card_le_card sub
    exact pair_lists_hall_two P H hn pair large linear c inj F sub (by omega))
  let d (a : Finset (Fin n)) := if ha : a ∈ P then f ⟨a,ha⟩ else c a
  have onP (a) (ha : a ∈ P) : d a = f ⟨a,ha⟩ := dif_pos ha
  have onH (a) (ha : a ∈ H) : d a = c a := by
    apply dif_neg
    intro ap
    have small := pair a ap
    have big := large a ha
    omega
  have sameP : Set.InjOn d (P : Set (Finset (Fin n))) := by
    intro a ha b hb eqn
    rw [onP a ha, onP b hb] at eqn
    exact congrArg Subtype.val (distinct eqn)
  have cross (a) (ha : a ∈ P) (b) (hb : b ∈ H) (hit : (a ∩ b).Nonempty) : d a ≠ d b := by
    rw [onP a ha, onH b hb]
    intro eqn
    have banned := not_mem_supportList_iff.mpr ⟨b, hb, hit, eqn.symm⟩
    exact banned (listed ⟨a,ha⟩)
  refine ⟨d, onH, sameP, ?_⟩
  intro a ha b hb ne hit
  rcases mem_union.mp ha with ap | ah <;> rcases mem_union.mp hb with bp | bh
  · exact fun eqn => ne (sameP ap bp eqn)
  · exact cross a ap b bh hit
  · have rev : (b ∩ a).Nonempty := by rwa [inter_comm]
    exact (cross b bp a ah rev).symm
  · rw [onH a ah, onH b bh]
    exact fun eqn => ne (inj ah bh eqn)

end W64.PairPalette
