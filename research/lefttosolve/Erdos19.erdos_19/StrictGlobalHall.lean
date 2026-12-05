import GlobalHall
import PaletteTransversals
import FourTransversals
import DisjointTransversals

open Finset

namespace W64.PairPalette

private theorem strict_star_pair_union {n d k : ℕ} (H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n)))) {u v w : Fin n} (vw : v ≠ w)
    (small : k ≤ d) (room : k + 2 ≤ n)
    (budget : 2 * (H.filter fun A => u ∈ A).card + d + 1 ≤ n) :
    k < (pairList H c u v ∪ pairList H c u w).card := by
  classical
  have lists : pairList H c u v ∪ pairList H c u w =
      univ \ (heavyColors H c u ∪ (heavyColors H c v ∩ heavyColors H c w)) := by
    ext k
    simp only [pairList, mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
    tauto
  have common := heavyColors_common_le_one H c linear inj vw
  have center : (heavyColors H c u).card ≤ (H.filter fun A => u ∈ A).card := card_image_le
  have union := card_union_le (heavyColors H c u) (heavyColors H c v ∩ heavyColors H c w)
  have total := card_sdiff_add_card_eq_card
    (subset_univ (heavyColors H c u ∪ (heavyColors H c v ∩ heavyColors H c w)))
  simp only [card_univ, Fintype.card_fin] at total
  rw [lists]
  omega

/-- A nonempty subfamily with four unused places has strict Hall slack. -/
theorem strict_pair_lists_hall_unconditional {n : ℕ} (P H : Finset (Finset (Fin n))) (hn : 8 ≤ n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (F : Finset (Finset (Fin n))) (sub : F ⊆ P) (nonempty : F.Nonempty) (room : F.card + 4 ≤ n) :
    F.card < (F.biUnion (supportList H c)).card := by
  classical
  let U := F.biUnion (supportList H c)
  change F.card < U.card
  have linH (A) (ha : A ∈ H) (B) (hb : B ∈ H) (ne : A ≠ B) :=
    linear A (mem_union_right _ ha) B (mem_union_right _ hb) ne
  have inc (u) := heavy_pair_incidence P H pair large linear u
  have included (A) (ha : A ∈ F) : supportList H c A ⊆ U :=
    fun _ hk => mem_biUnion.mpr ⟨A,ha,hk⟩
  rcases pair_intersection_trichotomy F nonempty (fun A ha => pair A (sub ha)) with
    ⟨a,ha,b,hb,_,apart⟩ | ⟨u,star⟩ | ⟨a,b,d,ab,ad,bd,hab,hbd,had⟩
  · let M := (univ : Finset (Fin n)) \ U
    have total : M.card + U.card = n := by
      simpa only [M, card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ U)
    have sparse (e) (he : e ∈ F) (A) (hA : A ∈ H) : (e ∩ A).card ≤ 1 := by
      apply linear e (mem_union_left _ (sub he)) A (mem_union_right _ hA)
      intro same
      have thin := pair e (sub he)
      have thick := large A hA
      rw [same] at thin
      omega
    by_contra bad
    have four : 4 ≤ M.card := by omega
    obtain ⟨B, distinct, member, meets, cap⟩ :=
      missing_colors_transversals F H c nonempty inj sparse four
    have tiny := four_transversals_bound F B (fun e he => pair e (sub he))
      (fun i j ne => linH _ (member i) _ (member j) (fun eqn => ne (distinct eqn)))
      meets cap ha hb apart
    have five : 5 ≤ M.card := by omega
    obtain ⟨D, different, inH, hits, _⟩ :=
      missing_colors_transversals F H c nonempty inj sparse five
    let W := (univ : Finset (Fin 5)).image D
    have dsize : W.card = 5 := by
      change ((univ : Finset (Fin 5)).image D).card = 5
      rw [card_image_of_injective _ different, card_univ, Fintype.card_fin]
    have subset : W ⊆ H := by
      intro A hA
      obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      exact inH i
    have hitW (e) (he : e ∈ F) (A) (hA : A ∈ W) : (e ∩ A).Nonempty := by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      exact hits e he i
    have upper := Erdos19Packing.two_disjoint_transversals W a b apart
      (fun A hA C hC => linH A (subset hA) C (subset hC)) (hitW a ha) (hitW b hb)
    rw [dsize, pair a (sub ha), pair b (sub hb)] at upper
    omega
  · obtain ⟨a, ha⟩ := nonempty
    obtain ⟨v,uv,sa⟩ := pair_with_endpoint (pair a (sub ha)) (star a ha)
    by_cases many : 1 < F.card
    · obtain ⟨e,he,f,hf,ne⟩ := one_lt_card.mp many
      obtain ⟨x,_,ex⟩ := pair_with_endpoint (pair e (sub he)) (star e he)
      obtain ⟨y,_,fy⟩ := pair_with_endpoint (pair f (sub hf)) (star f hf)
      have xy : x ≠ y := fun eqn =>
        ne (ex.trans ((congrArg (fun z : Fin n => ({u,z} : Finset (Fin n))) eqn).trans fy.symm))
      have atU : F ⊆ P.filter (fun e => u ∈ e) := fun e he => mem_filter.mpr ⟨sub he,star e he⟩
      have bound := strict_star_pair_union H c linH inj xy (card_le_card atU) (by omega) (inc u)
      have lists : pairList H c u x ∪ pairList H c u y ⊆ U := by
        intro k hk
        rcases mem_union.mp hk with h | h
        · apply included e he
          rwa [ex,supportList_pair]
        · apply included f hf
          rwa [fy,supportList_pair]
      exact lt_of_lt_of_le bound (card_le_card lists)
    · have budget (z) (hz : z ∈ a) : 2 * (heavyColors H c z).card + 1 + 1 ≤ n := by
        have degree : 0 < (P.filter (fun e => z ∈ e)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨sub ha,hz⟩⟩
        have colors : (heavyColors H c z).card ≤ (H.filter (fun A => z ∈ A)).card := card_image_le
        have bound := inc z
        omega
      have au : u ∈ a := star a ha
      have av : v ∈ a := by simp [sa]
      have both := residual_list (dx := 1) (dy := 1) (heavyColors H c u) (heavyColors H c v)
        (budget u au) (budget v av)
      change 1 + 1 + 2 ≤ 2 * (pairList H c u v).card at both
      have bigger := card_le_card (included a ha)
      rw [sa,supportList_pair] at bigger
      omega
  · have allColors : (univ : Finset (Fin n)) ⊆ U := by
      intro k _
      rcases triangle_lists_cover P H c large linear inj ab ad bd (sub hab) (sub hbd) (sub had) k with h | h | h
      · exact included _ hab h
      · exact included _ hbd h
      · exact included _ had h
    have count := card_le_card allColors
    simp only [card_univ,Fintype.card_fin] at count
    omega

/-- The strict bound for a pair family whose endpoints lie on heavy supports. -/
theorem strict_pair_lists_hall {n : ℕ} (P H : Finset (Finset (Fin n))) (hn : 8 ≤ n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (_covered : ∀ e ∈ P, ∀ u ∈ e, ∃ A ∈ H, u ∈ A)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (F : Finset (Finset (Fin n))) (sub : F ⊆ P) (nonempty : F.Nonempty) (room : F.card + 4 ≤ n) :
    F.card < (F.biUnion (supportList H c)).card :=
  strict_pair_lists_hall_unconditional P H hn pair large linear c inj F sub nonempty room

end W64.PairPalette
