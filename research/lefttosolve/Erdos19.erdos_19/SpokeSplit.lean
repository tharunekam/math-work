import SharpGlobalHall
import TwoBlockerPairs

namespace W64.PairPalette

open Finset

/-- An exterior spoke leaves at most n−2 crossing edges. The two parts
have separate systems of representatives and can reuse each other's colors. -/
theorem color_spoke_split {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (hn : 8 ≤ n) (count : P.card + 1 = n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H) (distinct : B ≠ C)
    (hitB : ∀ e ∈ P, (e ∩ B).card = 1) (hitC : ∀ e ∈ P, (e ∩ C).card = 1)
    (spoke : ∃ e ∈ P, exteriorSpoke B C e) :
    ∃ g : Finset (Fin n) → Fin n, (∀ e ∈ P, g e ∈ supportList H c e) ∧
      ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).Nonempty → g e ≠ g f := by
  classical
  let S := P.filter (exteriorSpoke B C)
  let T := P \ S
  have sP : S ⊆ P := filter_subset _ _
  have tP : T ⊆ P := sdiff_subset
  have asSpoke (e) (he : e ∈ S) : exteriorSpoke B C e := (mem_filter.mp he).2
  have asCross (e) (he : e ∈ T) : crossing B C e := by
    have hp := tP he
    exact (two_transversal_pair (pair e hp) (hitB e hp) (hitC e hp)).resolve_right
      (fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨hp,h⟩))
  have cap := linear B (mem_union_right P hB) C (mem_union_right P hC) distinct
  obtain ⟨w,hw,hs⟩ := spoke
  have pos : 0 < S.card := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,hs⟩⟩
  have parts : T.card + S.card = P.card := card_sdiff_add_card_eq_card sP
  obtain ⟨f,finj,flist⟩ := distinct_pair_colors_of_hall S H c (by
    intro F sub
    have few := card_le_card (sub.trans sP)
    apply pair_lists_hall_intersecting P H c pair large linear inj F (sub.trans sP) (by omega)
    intro a ha b hb
    exact not_disjoint_iff_nonempty_inter.mpr (spoke_intersection cap (asSpoke a (sub ha))
      (asSpoke b (sub hb))))
  obtain ⟨j,jinj,jlist⟩ := distinct_pair_colors_of_hall T H c (by
    intro F sub
    have few := card_le_card sub
    exact pair_lists_hall_two P H (by omega) pair large linear c inj F (sub.trans tP) (by omega))
  let g (e : Finset (Fin n)) : Fin n :=
    if a : e ∈ S then f ⟨e,a⟩ else if b : e ∈ T then j ⟨e,b⟩ else c e
  have onS (e) (he : e ∈ S) : g e = f ⟨e,he⟩ := dif_pos he
  have onT (e) (he : e ∈ T) : g e = j ⟨e,he⟩ := by
    simp only [g, dif_neg (mem_sdiff.mp he).2, dif_pos he]
  have split (e) (he : e ∈ P) : e ∈ S ∨ e ∈ T := by
    by_cases hs' : e ∈ S
    · exact Or.inl hs'
    · exact Or.inr (mem_sdiff.mpr ⟨he,hs'⟩)
  refine ⟨g, ?_, ?_⟩
  · intro e he
    rcases split e he with s | t
    · rw [onS e s]
      exact flist ⟨e,s⟩
    · rw [onT e t]
      exact jlist ⟨e,t⟩
  · intro e he d hd ne meet
    rcases split e he with es | et <;> rcases split d hd with ds | dt
    · rw [onS e es, onS d ds]
      exact fun h => ne (congrArg Subtype.val (finj h))
    · exact ((not_disjoint_iff_nonempty_inter.mpr meet)
        (crossing_disjoint_spoke (asCross d dt) (asSpoke e es)).symm).elim
    · exact ((not_disjoint_iff_nonempty_inter.mpr meet)
        (crossing_disjoint_spoke (asCross e et) (asSpoke d ds))).elim
    · rw [onT e et, onT d dt]
      exact fun h => ne (congrArg Subtype.val (jinj h))

end W64.PairPalette
