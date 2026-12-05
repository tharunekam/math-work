import GlobalHall
import PairAssembly
import TwoBlockerPairs

namespace W64.PairPalette

open Finset

/-- Exterior spokes admit distinct list representatives. When the family is
nonempty all its edges contain the unique point of the blocker intersection.
The incidence budget at that point bounds every subfamily in Hall's test. -/
theorem listed_exterior_spokes {n : ℕ} (P H S : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (sub : S ⊆ P)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    {B C : Finset (Fin n)} (cap : (B ∩ C).card ≤ 1)
    (spokes : ∀ e ∈ S, exteriorSpoke B C e) :
    ∃ f : S → Fin n, Function.Injective f ∧ ∀ e : S, f e ∈ supportList H c e.val := by
  classical
  apply distinct_pair_colors_of_hall S H c
  intro F hF
  have small : F.card ≤ n := by
    by_cases nonempty : F.Nonempty
    · obtain ⟨a, ha⟩ := nonempty
      obtain ⟨x, hx, _, _, _⟩ := spokes a (hF ha)
      have pencil : F ⊆ P.filter (fun e => x ∈ e) := by
        intro e he
        refine mem_filter.mpr ⟨sub (hF he), ?_⟩
        obtain ⟨u, hu, v, _, eqn⟩ := spokes e (hF he)
        have same := card_le_one.mp cap x hx u hu
        rw [eqn, same]
        exact mem_insert_self _ _
      have count := card_le_card pencil
      have budget := heavy_pair_incidence P H pair large linear x
      omega
    · rw [not_nonempty_iff_eq_empty.mp nonempty]
      simp
  apply pair_lists_hall_intersecting P H c pair large linear inj F (hF.trans sub) small
  intro a ha b hb
  exact not_disjoint_iff_nonempty_inter.mpr
    (spoke_intersection cap (spokes a (hF ha)) (spokes b (hF hb)))

/-- Given a listed coloring of the crossing pairs, extend the heavy coloring
over every pair meeting both blockers once. The exterior spokes can use any
of the crossing colors since no spoke meets a crossing pair. -/
theorem color_two_transversal_of_crossing {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H) (distinct : B ≠ C)
    (hitB : ∀ e ∈ P, (e ∩ B).card = 1) (hitC : ∀ e ∈ P, (e ∩ C).card = 1)
    (crossColor : ∀ T ⊆ P, (∀ e ∈ T, crossing B C e) →
      ∃ j : Finset (Fin n) → Fin n, (∀ e ∈ T, j e ∈ supportList H c e) ∧
        ∀ e ∈ T, ∀ f ∈ T, e ≠ f → (e ∩ f).Nonempty → j e ≠ j f) :
    ∃ d : Finset (Fin n) → Fin n, (∀ A ∈ H, d A = c A) ∧
      ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).Nonempty → d e ≠ d f := by
  classical
  let S := P.filter (exteriorSpoke B C)
  let T := P \ S
  have sp : S ⊆ P := filter_subset _ _
  have tp : T ⊆ P := sdiff_subset
  have spoke (e) (he : e ∈ S) : exteriorSpoke B C e := (mem_filter.mp he).2
  have cross (e) (he : e ∈ T) : crossing B C e := by
    have hp := tp he
    apply (two_transversal_pair (pair e hp) (hitB e hp) (hitC e hp)).resolve_right
    exact fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨hp,h⟩)
  have cap := linear B (mem_union_right P hB) C (mem_union_right P hC) distinct
  obtain ⟨s, sl, sc⟩ := total_listed_of_sdr S H c
    (listed_exterior_spokes P H S c sp pair large linear inj cap spoke)
  obtain ⟨j, jl, jc⟩ := crossColor T tp cross
  let g (e : Finset (Fin n)) := if e ∈ S then s e else j e
  apply assemble_listed_pairs P H c pair large inj g
  · intro e he
    by_cases es : e ∈ S
    · simpa only [g, if_pos es] using sl e es
    · simpa only [g, if_neg es] using jl e (mem_sdiff.mpr ⟨he, es⟩)
  · intro e he f hf ne meet
    by_cases es : e ∈ S <;> by_cases fs : f ∈ S
    · simpa only [g, if_pos es, if_pos fs] using sc e es f fs ne meet
    · exact ((not_disjoint_iff_nonempty_inter.mpr meet)
        (crossing_disjoint_spoke (cross f (mem_sdiff.mpr ⟨hf, fs⟩)) (spoke e es)).symm).elim
    · exact ((not_disjoint_iff_nonempty_inter.mpr meet)
        (crossing_disjoint_spoke (cross e (mem_sdiff.mpr ⟨he, es⟩)) (spoke f fs))).elim
    · simpa only [g, if_neg es, if_neg fs] using
        jc e (mem_sdiff.mpr ⟨he, es⟩) f (mem_sdiff.mpr ⟨hf, fs⟩) ne meet

end W64.PairPalette
