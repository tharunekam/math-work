import W390LinearRepair

/-! On linear inputs the empty repair meets any fixed tolerance at large orders. -/

namespace W390LinearRepair

open W390 Filter

/-- The three vertex-pairs in each edge occur in no other edge. -/
theorem edge_pair_bound {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (linear : Linear G) :
    3 * G.card ≤ n.choose 2 := by
  classical
  let pairs := fun e : Finset (Fin n) => e.powersetCard 2
  have disj : (G : Set (Finset (Fin n))).PairwiseDisjoint pairs := by
    intro e he f hf ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨pe, two⟩ := Finset.mem_powersetCard.mp hp
    have pf := (Finset.mem_powersetCard.mp hq).1
    have sub : p ⊆ e ∩ f := fun _ hx => Finset.mem_inter.mpr ⟨pe hx, pf hx⟩
    have bound := (Finset.card_le_card sub).trans (linear e he f hf ne)
    omega
  have sub : G.biUnion pairs ⊆ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    intro p hp
    obtain ⟨e, _, pe⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp pe).2⟩
  calc
    3 * G.card = ∑ _e ∈ G, 3 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ G, (pairs e).card := by
      apply Finset.sum_congr rfl
      intro e he
      have three := (Finset.mem_powersetCard.mp (hG he)).2
      change 3 = (e.powersetCard 2).card
      rw [Finset.card_powersetCard, three]
      decide
    _ = (G.biUnion pairs).card := (Finset.card_biUnion disj).symm
    _ ≤ _ := Finset.card_le_card sub
    _ = n.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The unordered edge density of a linear triple system is at most 1/(n−2),
in a division-free form valid even at small orders. -/
theorem finite_density_bound {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (linear : Linear G) :
    G.card * (n - 2) ≤ n.choose 3 := by
  have choose_id : (n - 2) * n.choose 2 = 3 * n.choose 3 := by
    have h := (Nat.choose_mul (n := n) (k := 3) (s := 2) (by decide)).symm
    simpa only [show (3 : ℕ).choose 2 = 3 by decide, Nat.reduceSub,
      Nat.choose_one_right, Nat.mul_comm] using h
  apply (Nat.mul_le_mul_right_iff (by decide : 0 < 3)).mp
  calc
    G.card * (n - 2) * 3 = (3 * G.card) * (n - 2) := by ring
    _ ≤ n.choose 2 * (n - 2) := Nat.mul_le_mul_right _ (edge_pair_bound G hG linear)
    _ = n.choose 3 * 3 := by simpa only [Nat.mul_comm] using choose_id

theorem empty_edit_within_tolerance {n : ℕ} (η : ℝ) (hη : 0 ≤ η)
    (size : 1 ≤ η * ((n - 2 : ℕ) : ℝ)) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (linear : Linear G) :
    ((editCost G ∅ : ℕ) : ℝ) ≤ η * (n.choose 3 : ℝ) := by
  have bound : (G.card : ℝ) * ((n - 2 : ℕ) : ℝ) ≤ (n.choose 3 : ℝ) := by
    exact_mod_cast finite_density_bound G hG linear
  rw [show editCost G ∅ = G.card by simp [editCost]]
  calc
    (G.card : ℝ) = G.card * 1 := (mul_one _).symm
    _ ≤ G.card * (η * ((n - 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left size (by positivity)
    _ = η * (G.card * ((n - 2 : ℕ) : ℝ)) := by ring
    _ ≤ η * (n.choose 3 : ℝ) := mul_le_mul_of_nonneg_left bound hη

/-- For linear hosts H2 needs no assumption on the one-edge quartet count.
The order threshold depends only on the edit tolerance. -/
theorem eventual_empty_repair (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → Linear G →
      W390Structure.Clean (∅ : Finset (Finset (Fin n))) ∧
      ((editCost G ∅ : ℕ) : ℝ) ≤ η * (n.choose 3 : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / η)
  filter_upwards [eventually_ge_atTop (m + 2)] with n hn
  intro G hG linear
  have bound : (1 : ℝ) / η ≤ ((n - 2 : ℕ) : ℝ) :=
    hm.trans (by exact_mod_cast (show m ≤ n - 2 by omega))
  have size : 1 ≤ η * ((n - 2 : ℕ) : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp bound
  exact ⟨empty_clean n, empty_edit_within_tolerance η hη.le size G hG linear⟩

end W390LinearRepair
