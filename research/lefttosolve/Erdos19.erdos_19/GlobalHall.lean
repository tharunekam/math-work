import FourBlockers
import PairIntersections
import StarIncidences
import TriangleLists
import Mathlib.Combinatorics.Hall.Finite

namespace W64.PairPalette

open Finset

/-- The star and triangle alternatives in Hall's test require no count
restriction beyond the number of colors. -/
theorem pair_lists_hall_from_disjoint {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (pair : ∀ A ∈ P, A.card = 2)
    (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ A ∈ P ∪ H, ∀ B ∈ P ∪ H, A ≠ B → (A ∩ B).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n)))) (F : Finset (Finset (Fin n)))
    (sub : F ⊆ P) (small : F.card ≤ n)
    (separated : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B →
      F.card ≤ (F.biUnion (supportList H c)).card) :
    F.card ≤ (F.biUnion (supportList H c)).card := by
  classical
  by_cases nonempty : F.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp nonempty]
    simp
  have linH (A) (ha : A ∈ H) (B) (hb : B ∈ H) (ne : A ≠ B) :=
    linear A (mem_union_right P ha) B (mem_union_right P hb) ne
  let U := F.biUnion (supportList H c)
  change F.card ≤ U.card
  have included (A) (ha : A ∈ F) : supportList H c A ⊆ U :=
    fun _ hk => mem_biUnion.mpr ⟨A, ha, hk⟩
  rcases pair_intersection_trichotomy F nonempty (fun A h => pair A (sub h)) with
    ⟨A, ha, B, hb, ne, sep⟩ | ⟨u, star⟩ | ⟨a, b, d, ab, ad, bd, hab, hbd, had⟩
  · exact separated A ha B hb ne sep
  · by_cases many : 1 < F.card
    · obtain ⟨A, ha, B, hb, ne⟩ := one_lt_card.mp many
      obtain ⟨v, _, eqA⟩ := pair_with_endpoint (pair A (sub ha)) (star A ha)
      obtain ⟨w, _, eqB⟩ := pair_with_endpoint (pair B (sub hb)) (star B hb)
      have vw : v ≠ w := by
        intro eq
        exact ne (eqA.trans ((congrArg (fun x : Fin n => ({u, x} : Finset (Fin n))) eq).trans eqB.symm))
      have bound := le_card_union_pairList H c linH inj vw (heavy_pair_incidence P H pair large linear u)
      have atU : F ⊆ P.filter (fun A => u ∈ A) := fun A ha => mem_filter.mpr ⟨sub ha, star A ha⟩
      have lists : pairList H c u v ∪ pairList H c u w ⊆ U := by
        intro k hk
        rcases mem_union.mp hk with h | h
        · apply included A ha
          rwa [eqA, supportList_pair]
        · apply included B hb
          rwa [eqB, supportList_pair]
      exact (card_le_card atU).trans (bound.trans (card_le_card lists))
    · obtain ⟨A, ha⟩ := nonempty
      obtain ⟨u, v, _, eq⟩ := card_eq_two.mp (pair A (sub ha))
      have budget (x : Fin n) : 2 * (heavyColors H c x).card + 0 + 1 ≤ n := by
        have colors : (heavyColors H c x).card ≤ (H.filter fun a => x ∈ a).card := card_image_le
        have cap := heavy_pair_incidence P H pair large linear x
        omega
      have cap := residual_list (dx := 0) (dy := 0) (heavyColors H c u) (heavyColors H c v)
        (budget u) (budget v)
      change 0 + 0 + 2 ≤ 2 * (pairList H c u v).card at cap
      have inc := card_le_card (included A ha)
      rw [eq, supportList_pair] at inc
      omega
  · have allColors : (univ : Finset (Fin n)) ⊆ U := by
      intro k _
      rcases triangle_lists_cover P H c large linear inj ab ad bd (sub hab) (sub hbd) (sub had) k with h | h | h
      · exact included _ hab h
      · exact included _ hbd h
      · exact included _ had h
    have allSize := card_le_card allColors
    simp only [card_univ, Fintype.card_fin] at allSize
    omega

/-- Intersecting tests in Hall's condition are automatic. -/
theorem pair_lists_hall_intersecting {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (pair : ∀ A ∈ P, A.card = 2)
    (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ A ∈ P ∪ H, ∀ B ∈ P ∪ H, A ≠ B → (A ∩ B).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n)))) (F : Finset (Finset (Fin n)))
    (sub : F ⊆ P) (small : F.card ≤ n) (sameSide : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B) :
    F.card ≤ (F.biUnion (supportList H c)).card :=
  pair_lists_hall_from_disjoint P H c pair large linear inj F sub small
    (fun A ha B hb _ sep => (sameSide A ha B hb sep).elim)

/-- Hall's cardinal inequality when at least four palette slots remain
beyond the number of pairs. -/
theorem pair_lists_hall_four {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (pair : ∀ A ∈ P, A.card = 2)
    (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ A ∈ P ∪ H, ∀ B ∈ P ∪ H, A ≠ B → (A ∩ B).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (F : Finset (Finset (Fin n))) (sub : F ⊆ P) (room : F.card + 4 ≤ n) :
    F.card ≤ (F.biUnion (supportList H c)).card := by
  classical
  have linH (A) (ha : A ∈ H) (B) (hb : B ∈ H) (ne : A ≠ B) :=
    linear A (mem_union_right P ha) B (mem_union_right P hb) ne
  apply pair_lists_hall_from_disjoint P H c pair large linear inj F sub (by omega)
  intro A ha B hb _ sep
  have endpoints : ∀ e : Finset (Fin n), ∃ u v : Fin n, e ∈ F → e = {u,v} := by
    intro e
    by_cases he : e ∈ F
    · obtain ⟨u, v, _, eq⟩ := card_eq_two.mp (pair e (sub he))
      exact ⟨u, v, fun _ => eq⟩
    · exact ⟨c ∅, c ∅, fun h => (he h).elim⟩
  choose tail head shape using endpoints
  have sep' : Disjoint ({tail A, head A} : Finset (Fin n)) {tail B, head B} := by
    rwa [← shape A ha, ← shape B hb]
  have cap := four_common_blocking_colors F tail head H c linH inj ha hb sep'
  have compare : F.biUnion (fun e => pairList H c (tail e) (head e)) ⊆ F.biUnion (supportList H c) := by
    intro k hk
    obtain ⟨e, he, inside⟩ := mem_biUnion.mp hk
    have eq : supportList H c e = pairList H c (tail e) (head e) :=
      (congrArg (supportList H c) (shape e he)).trans (supportList_pair H c _ _)
    exact mem_biUnion.mpr ⟨e, he, eq.symm ▸ inside⟩
  have total := card_sdiff_add_card_eq_card
    (subset_univ (F.biUnion (fun e => pairList H c (tail e) (head e))))
  simp only [card_univ, Fintype.card_fin] at total
  have := card_le_card compare
  omega

/-- Turn the cardinal formulation on actual supports into distinct representatives. -/
theorem distinct_pair_colors_of_hall {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (hall : ∀ F, F ⊆ P → F.card ≤ (F.biUnion (supportList H c)).card) :
    ∃ f : P → Fin n, Function.Injective f ∧ ∀ a : P, f a ∈ supportList H c a.val := by
  classical
  apply (all_card_le_biUnion_card_iff_exists_injective (fun a : P => supportList H c a.val)).mp
  intro T
  let F := T.image (fun a : P => a.val)
  have small : F ⊆ P := by
    intro A ha
    obtain ⟨a, _, rfl⟩ := mem_image.mp ha
    exact a.property
  have fc : F.card = T.card := card_image_of_injective T Subtype.val_injective
  have bound := hall F small
  have sub : F.biUnion (supportList H c) ⊆ T.biUnion (fun a : P => supportList H c a.val) := by
    intro k hk
    obtain ⟨A, ha, hit⟩ := mem_biUnion.mp hk
    obtain ⟨a, atT, rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨a, atT, hit⟩
  exact fc ▸ bound.trans (card_le_card sub)

/-- Distinct permitted colors for all pairs whenever |P|+4≤n. -/
theorem distinct_pair_colors_four {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (pair : ∀ A ∈ P, A.card = 2)
    (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ A ∈ P ∪ H, ∀ B ∈ P ∪ H, A ≠ B → (A ∩ B).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n)))) (room : P.card + 4 ≤ n) :
    ∃ f : P → Fin n, Function.Injective f ∧ ∀ a : P, f a ∈ supportList H c a.val :=
  distinct_pair_colors_of_hall P H c (fun F sub =>
    pair_lists_hall_four P H c pair large linear inj F sub
      ((Nat.add_le_add_right (card_le_card sub) 4).trans room))

end W64.PairPalette
