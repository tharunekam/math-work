import W390Clone
import W390Structure

namespace W390Clone

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem induced_subset_faces (G : Finset (Finset V))
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    G.hypergraphInduce S ⊆ S.powersetCard 3 := by
  intro e he
  obtain ⟨hedge, sub⟩ := Finset.mem_filter.mp he
  exact Finset.mem_powersetCard.mpr ⟨sub, (Finset.mem_powersetCard.mp (hG hedge)).2⟩

theorem cleanOn_univ_iff (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3) :
    CleanOn G Finset.univ ↔ W390Structure.Clean G := by
  constructor
  · intro h
    constructor
    · rintro ⟨S, hs, all⟩
      have eq : G.hypergraphInduce S = S.powersetCard 3 := by
        apply le_antisymm (induced_subset_faces G hG S)
        intro e he
        exact Finset.mem_filter.mpr ⟨all he, (Finset.mem_powersetCard.mp he).1⟩
      apply (h S (Finset.subset_univ _) hs).2
      simpa only [eq, Finset.card_powersetCard, hs] using (show (4 : ℕ).choose 3 = 4 by decide)
    · exact fun S hs => (h S (Finset.subset_univ _) hs).1
  · rintro ⟨noFour, noOne⟩ S _ hs
    refine ⟨noOne S hs, ?_⟩
    intro eq
    have eqset : G.hypergraphInduce S = S.powersetCard 3 := by
      apply Finset.eq_of_subset_of_card_le (induced_subset_faces G hG S)
      simpa only [Finset.card_powersetCard, hs, eq] using (show (4 : ℕ).choose 3 ≤ 4 by decide)
    apply noFour
    refine ⟨S, hs, ?_⟩
    intro e he
    have hi : e ∈ G.hypergraphInduce S := eqset.symm ▸ he
    exact (Finset.mem_filter.mp hi).1

/-- Replacing the vertices outside the clean set changes at most one triple
for each choice of an exceptional vertex and an unordered pair of vertices. -/
theorem clone_edit_bound (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (C : Finset V) (a : V) :
    (G \ clone C a G).card + (clone C a G \ G).card ≤
      (Finset.univ \ C).card * (Fintype.card V).choose 2 := by
  classical
  let H := clone C a G
  let D := (G \ H) ∪ (H \ G)
  let P := (Finset.univ \ C) ×ˢ ((Finset.univ : Finset V).powersetCard 2)
  let covers := P.image (fun p : V × Finset V => insert p.1 p.2)
  have disj : Disjoint (G \ H) (H \ G) := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have sub : D ⊆ covers := by
    intro e he
    have info : e.card = 3 ∧ ¬ (e ∈ H ↔ e ∈ G) := by
      rcases Finset.mem_union.mp he with h | h
      · obtain ⟨hG', hH'⟩ := Finset.mem_sdiff.mp h
        exact ⟨(Finset.mem_powersetCard.mp (hG hG')).2, fun both => hH' (both.mpr hG')⟩
      · obtain ⟨hH', hG'⟩ := Finset.mem_sdiff.mp h
        exact ⟨((mem_pull (retract C a) G e).mp hH').1, fun both => hG' (both.mp hH')⟩
    obtain ⟨x, hx, hxc⟩ := changed_meets_exception G hG C a e info.2
    have pair : e.erase x ∈ (Finset.univ : Finset V).powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hx, info.1]⟩
    apply Finset.mem_image.mpr
    exact ⟨(x, e.erase x), Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxc⟩, pair⟩, Finset.insert_erase hx⟩
  change (G \ H).card + (H \ G).card ≤ _
  calc
    (G \ H).card + (H \ G).card = D.card := (Finset.card_union_of_disjoint disj).symm
    _ ≤ covers.card := Finset.card_le_card sub
    _ ≤ P.card := Finset.card_image_le
    _ = _ := by simp only [P, Finset.card_product, Finset.card_powersetCard, Finset.card_univ]

/-- A nonempty clean vertex set gives a simultaneous, quantitative repair. -/
theorem repair_from_clean_vertices (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (C : Finset V) (hne : C.Nonempty) (hclean : CleanOn G C) :
    ∃ H : Finset (Finset V), H ⊆ Finset.univ.powersetCard 3 ∧ W390Structure.Clean H ∧
      (G \ H).card + (H \ G).card ≤ (Finset.univ \ C).card * (Fintype.card V).choose 2 := by
  obtain ⟨a, ha⟩ := hne
  have uniform := pull_uniform (retract C a) G
  exact ⟨clone C a G, uniform, (cleanOn_univ_iff _ uniform).mp (clone_clean G hG C a ha hclean),
    clone_edit_bound G hG C a⟩

end W390Clone
