import W390SharpEditLower

/-! Exact repair distance for linear three-uniform hypergraphs. -/

namespace W390LinearRepair

open W390

/-- Any two distinct edges have at most one common vertex. -/
def Linear {n : ℕ} (G : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e ∩ f).card ≤ 1

/-- Linearity can be tested on individual four-sets. -/
theorem linear_iff_quartets {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    Linear G ↔ ∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≤ 1 := by
  have three {e : Finset (Fin n)} (he : e ∈ G) : e.card = 3 :=
    (Finset.mem_powersetCard.mp (hG he)).2
  constructor
  · intro lin S hS
    apply Finset.card_le_one.mpr
    intro e ein f fin
    obtain ⟨he, es⟩ := Finset.mem_filter.mp ein
    obtain ⟨hf, fs⟩ := Finset.mem_filter.mp fin
    by_contra hne
    have hi := lin e he f hf hne
    have ec := three he
    have fc := three hf
    have count := Finset.card_union_add_card_inter e f
    have bound := Finset.card_le_card (Finset.union_subset es fs)
    omega
  · intro sparse e he f hf hne
    by_contra! hover
    have es : e ⊆ e ∪ f := fun _ hx => Finset.mem_union.mpr (Or.inl hx)
    have fs : f ⊆ e ∪ f := fun _ hx => Finset.mem_union.mpr (Or.inr hx)
    have ec := three he
    have fc := three hf
    have bigger : 3 < (e ∪ f).card := by
      by_contra! small
      have ea := Finset.eq_of_subset_of_card_le es (by omega)
      have fa := Finset.eq_of_subset_of_card_le fs (by omega)
      exact hne (ea.trans fa.symm)
    have count := Finset.card_union_add_card_inter e f
    have four : (e ∪ f).card = 4 := by omega
    have ein : e ∈ G.hypergraphInduce (e ∪ f) := Finset.mem_filter.mpr ⟨he, es⟩
    have fin : f ∈ G.hypergraphInduce (e ∪ f) := Finset.mem_filter.mpr ⟨hf, fs⟩
    exact hne (Finset.card_le_one.mp (sparse (e ∪ f) four) e ein f fin)

/-- Four-vertex extensions of an unordered edge. -/
def star {n : ℕ} (e : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard 4).filter (e ⊆ ·)

theorem star_card {n : ℕ} (e : Finset (Fin n)) (he : e.card = 3) :
    (star e).card = n - 3 := by
  have h := Finset.card_filter_powersetCard_subset e Finset.univ 4
    (Finset.subset_univ _) (show e.card ≤ 4 by omega)
  simpa only [star, Finset.card_univ, Fintype.card_fin, he, Nat.reduceSub,
    Nat.choose_one_right] using h

theorem singleFour_eq_biUnion {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (lin : Linear G) :
    singleFour G = G.biUnion star := by
  classical
  ext S
  constructor
  · intro hS
    obtain ⟨four, one⟩ := mem_singleFour.mp hS
    obtain ⟨e, ein⟩ := Finset.card_pos.mp (show 0 < (G.hypergraphInduce S).card by omega)
    obtain ⟨he, sub⟩ := Finset.mem_filter.mp ein
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, four⟩, sub⟩⟩
  · intro hS
    obtain ⟨e, he, inside⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨four, sub⟩ := Finset.mem_filter.mp inside
    have h4 := (Finset.mem_powersetCard.mp four).2
    have low := (linear_iff_quartets G hG).mp lin S h4
    have pos : 0 < (G.hypergraphInduce S).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, sub⟩⟩
    exact mem_singleFour.mpr ⟨h4, by omega⟩

/-- Each edge accounts for exactly n−3 different one-edge four-sets. -/
theorem singleFour_card {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (lin : Linear G) :
    (singleFour G).card = G.card * (n - 3) := by
  classical
  have disj : (G : Set (Finset (Fin n))).PairwiseDisjoint star := by
    intro e he f hf different
    apply Finset.disjoint_left.mpr
    intro S se sf
    obtain ⟨four, es⟩ := Finset.mem_filter.mp se
    have fs := (Finset.mem_filter.mp sf).2
    have low := (linear_iff_quartets G hG).mp lin S (Finset.mem_powersetCard.mp four).2
    exact different (Finset.card_le_one.mp low e (Finset.mem_filter.mpr ⟨he, es⟩)
      f (Finset.mem_filter.mpr ⟨hf, fs⟩))
  calc
    _ = (G.biUnion star).card := congrArg Finset.card (singleFour_eq_biUnion G hG lin)
    _ = ∑ e ∈ G, (star e).card := Finset.card_biUnion disj
    _ = ∑ _e ∈ G, (n - 3) := Finset.sum_congr rfl
      (fun e he => star_card e (Finset.mem_powersetCard.mp (hG he)).2)
    _ = _ := by simp

/-- Every bad input quartet contains a changed edge of any clean repair. -/
theorem quartet_cover {n : ℕ} (G H : Finset (Finset (Fin n))) (clean : W390Structure.Clean H) :
    singleFour G ⊆ ((G \ H) ∪ (H \ G)).biUnion star := by
  classical
  intro S bad
  obtain ⟨four, one⟩ := mem_singleFour.mp bad
  by_contra missing
  have outside {e : Finset (Fin n)} (es : e ⊆ S) : e ∉ (G \ H) ∪ (H \ G) := by
    intro ed
    exact missing (Finset.mem_biUnion.mpr ⟨e, ed, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, four⟩, es⟩⟩)
  have equal : G.hypergraphInduce S = H.hypergraphInduce S := by
    ext e
    constructor
    · intro a
      obtain ⟨he, es⟩ := Finset.mem_filter.mp a
      apply Finset.mem_filter.mpr
      refine ⟨?_, es⟩
      by_contra absent
      exact outside es (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, absent⟩))
    · intro a
      obtain ⟨he, es⟩ := Finset.mem_filter.mp a
      apply Finset.mem_filter.mpr
      refine ⟨?_, es⟩
      by_contra absent
      exact outside es (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, absent⟩))
  exact clean.2 S four (equal ▸ one)

theorem tetrahedron_free {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (lin : Linear G) :
    ¬ G.ContainsCompleteHypergraph 3 4 := by
  rintro ⟨S, four, full⟩
  have sub : S.powersetCard 3 ⊆ G.hypergraphInduce S := by
    intro e he
    exact Finset.mem_filter.mpr ⟨full he, (Finset.mem_powersetCard.mp he).1⟩
  have h := (Finset.card_le_card sub).trans ((linear_iff_quartets G hG).mp lin S four)
  rw [Finset.card_powersetCard, four] at h
  exact (by decide : ¬ (4 : ℕ).choose 3 ≤ 1) h

theorem empty_clean (n : ℕ) : W390Structure.Clean (∅ : Finset (Finset (Fin n))) := by
  refine ⟨tetrahedron_free ∅ (Finset.empty_subset _) (by simp [Linear]), ?_⟩
  intro S _
  simp [Finset.hypergraphInduce]

/-- Even without the tetrahedron restriction, each repair costs at least one edit
per original edge. -/
theorem card_le_edits {n : ℕ} (hn : 4 ≤ n) (G H : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hH : H ⊆ Finset.univ.powersetCard 3)
    (lin : Linear G) (no_single : ∀ S : Finset (Fin n), S.card = 4 →
      (H.hypergraphInduce S).card ≠ 1) :
    G.card ≤ editCost G H := by
  have h := W390SharpEditLower.repair_lower G H hG hH no_single
  rw [singleFour_card G hG lin] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

/-- Deleting all edges realizes the minimum, even among repairs that only
exclude one-edge four-sets. The minimum is attained by a tetrahedron-free repair. -/
theorem minimum_edit_cost {n : ℕ} (hn : 4 ≤ n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (lin : Linear G) :
    IsLeast {c : ℕ | ∃ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 ∧
      W390Structure.Clean H ∧ editCost G H = c} G.card := by
  refine ⟨⟨∅, Finset.empty_subset _, empty_clean n, by simp [editCost]⟩, ?_⟩
  rintro c ⟨H, hH, clean, rfl⟩
  exact card_le_edits hn G H hG hH lin clean.2

end W390LinearRepair
