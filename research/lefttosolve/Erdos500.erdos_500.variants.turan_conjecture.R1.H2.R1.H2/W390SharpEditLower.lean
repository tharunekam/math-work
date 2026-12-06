import W390Removal
import W390LocalStructure

/-! Sharp incidence lower bound for repairs in the unordered H2 edit metric. -/

namespace W390SharpEditLower

open W390

private theorem extensions {n : ℕ} (e : Finset (Fin n)) (he : e.card = 3) :
    (((Finset.univ : Finset (Fin n)).powersetCard 4).filter (e ⊆ ·)).card = n - 3 := by
  have h := Finset.card_filter_powersetCard_subset e Finset.univ 4
    (Finset.subset_univ _) (show e.card ≤ 4 by omega)
  simpa only [Finset.card_univ, Fintype.card_fin, he, Nat.reduceSub, Nat.choose_one_right] using h

/-- One changed unordered triple can affect at most n−3 quartet indicators.
This bounds even the symmetric difference of the two one-edge-quartet families. -/
theorem changed_quartets {n : ℕ} (G H : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hH : H ⊆ Finset.univ.powersetCard 3) :
    ((singleFour G \ singleFour H) ∪ (singleFour H \ singleFour G)).card ≤
      editCost G H * (n - 3) := by
  classical
  let D := (G \ H) ∪ (H \ G)
  let star (e : Finset (Fin n)) := ((Finset.univ : Finset (Fin n)).powersetCard 4).filter (e ⊆ ·)
  have cover : (singleFour G \ singleFour H) ∪ (singleFour H \ singleFour G) ⊆ D.biUnion star := by
    intro S hS
    have neq : G.hypergraphInduce S ≠ H.hypergraphInduce S := by
      intro heq
      have same : S ∈ singleFour G ↔ S ∈ singleFour H := by
        simp only [mem_singleFour, heq]
      rcases Finset.mem_union.mp hS with h | h
      · exact (Finset.mem_sdiff.mp h).2 (same.mp (Finset.mem_sdiff.mp h).1)
      · exact (Finset.mem_sdiff.mp h).2 (same.mpr (Finset.mem_sdiff.mp h).1)
    have h4 : S.card = 4 := by
      rcases Finset.mem_union.mp hS with h | h
      · exact (mem_singleFour.mp (Finset.mem_sdiff.mp h).1).1
      · exact (mem_singleFour.mp (Finset.mem_sdiff.mp h).1).1
    by_contra missing
    apply neq
    ext e
    have outside (sub : e ⊆ S) : e ∉ D := by
      intro ed
      apply missing
      exact Finset.mem_biUnion.mpr ⟨e, ed, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h4⟩, sub⟩⟩
    constructor
    · intro hg
      obtain ⟨ge, sub⟩ := Finset.mem_filter.mp hg
      apply Finset.mem_filter.mpr
      refine ⟨?_, sub⟩
      by_contra hh
      exact outside sub (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ge, hh⟩))
    · intro hh
      obtain ⟨he, sub⟩ := Finset.mem_filter.mp hh
      apply Finset.mem_filter.mpr
      refine ⟨?_, sub⟩
      by_contra hg
      exact outside sub (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, hg⟩))
  have count (e : Finset (Fin n)) (ed : e ∈ D) : (star e).card = n - 3 := by
    apply extensions
    rcases Finset.mem_union.mp ed with ge | he
    · exact (Finset.mem_powersetCard.mp (hG (Finset.mem_sdiff.mp ge).1)).2
    · exact (Finset.mem_powersetCard.mp (hH (Finset.mem_sdiff.mp he).1)).2
  calc
    _ ≤ (D.biUnion star).card := Finset.card_le_card cover
    _ ≤ ∑ e ∈ D, (star e).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ D, (n - 3) := Finset.sum_congr rfl count
    _ = D.card * (n - 3) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_union_le (G \ H) (H \ G))

/-- The tetrahedron-free part of cleanliness is unnecessary for this lower bound. -/
theorem repair_lower {n : ℕ} (G H : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hH : H ⊆ Finset.univ.powersetCard 3)
    (h : ∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) :
    (singleFour G).card ≤ editCost G H * (n - 3) := by
  have empty : singleFour H = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨size, one⟩ := mem_singleFour.mp hS
    exact h S size one
  simpa only [empty, Finset.sdiff_empty, Finset.empty_sdiff, Finset.union_empty]
    using changed_quartets G H hG hH

private theorem incidence (n : ℕ) : (n - 3) * n.choose 3 = 4 * n.choose 4 := by
  have h := (Nat.choose_mul (n := n) (k := 4) (s := 3) (by decide)).symm
  simpa only [show (4 : ℕ).choose 3 = 4 by decide, Nat.reduceSub, Nat.choose_one_right,
    Nat.mul_comm] using h

/-- In the registered normalization, the edit density is at least one quarter
of the density of one-edge four-sets, for each finite n ≥ 4. -/
theorem repair_density_lower {n : ℕ} (hn : 4 ≤ n) (G H : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hH : H ⊆ Finset.univ.powersetCard 3)
    (clean : W390Structure.Clean H) :
    ((singleFour G).card : ℝ) / (n.choose 4 : ℝ) ≤
      4 * ((editCost G H : ℕ) : ℝ) / (n.choose 3 : ℝ) := by
  have c3 : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n)
  have c4 : (0 : ℝ) < (n.choose 4 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  apply (div_le_div_iff₀ c4 c3).mpr
  exact_mod_cast (show (singleFour G).card * n.choose 3 ≤ 4 * editCost G H * n.choose 4 from calc
    _ ≤ (editCost G H * (n - 3)) * n.choose 3 :=
      Nat.mul_le_mul_right _ (repair_lower G H hG hH clean.2)
    _ = _ := by rw [Nat.mul_assoc, incidence]; ring)

theorem single_edge_count {n : ℕ} (e : Finset (Fin n)) (he : e.card = 3) :
    (singleFour {e}).card = n - 3 := by
  have eqn : singleFour {e} =
      ((Finset.univ : Finset (Fin n)).powersetCard 4).filter (e ⊆ ·) := by
    ext S
    by_cases sub : e ⊆ S
    · have hf : ({e} : Finset (Finset (Fin n))).filter (· ⊆ S) = {e} := by
        apply Finset.filter_eq_self.mpr
        intro t ht
        simpa only [Finset.mem_singleton.mp ht] using sub
      simp [mem_singleFour, Finset.hypergraphInduce, Finset.mem_powersetCard, hf, sub]
    · have hf : ({e} : Finset (Finset (Fin n))).filter (· ⊆ S) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro t ht
        simpa only [Finset.mem_singleton.mp ht] using sub
      simp [mem_singleFour, Finset.hypergraphInduce, Finset.mem_powersetCard, hf, sub]
  rw [eqn]
  exact extensions e he

/-- Sharpness for every host size. The input is already tetrahedron-free,
the repair is clean, and deleting its sole edge changes exactly n−3 one-edge quartets. -/
theorem attaining_single_edge {n : ℕ} (hn : 4 ≤ n) :
    ∃ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 ∧
      ¬ G.ContainsCompleteHypergraph 3 4 ∧
      W390Structure.Clean (∅ : Finset (Finset (Fin n))) ∧
      editCost G ∅ = 1 ∧ (singleFour G).card = n - 3 := by
  classical
  have existsEdge : ((Finset.univ : Finset (Fin n)).powersetCard 3).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using (show 3 ≤ n by omega))
  obtain ⟨e, he⟩ := existsEdge
  have efree (G : Finset (Finset (Fin n))) (small : G.card ≤ 1) :
      ¬ G.ContainsCompleteHypergraph 3 4 := by
    rintro ⟨S, h4, full⟩
    have impossible := (Finset.card_le_card full).trans small
    rw [Finset.card_powersetCard, h4] at impossible
    exact (by decide : ¬ (4 : ℕ).choose 3 ≤ 1) impossible
  refine ⟨{e}, Finset.singleton_subset_iff.mpr he, efree _ (by simp),
    ⟨efree _ (by simp), ?_⟩, by simp [editCost], single_edge_count e (Finset.mem_powersetCard.mp he).2⟩
  intro S _
  simp [Finset.hypergraphInduce]

end W390SharpEditLower
