import W390SevenDensity

/-! The high-defect side of the registered unordered density problem at its closed threshold. -/

namespace W390UnorderedThreshold

open Filter W251Limit

private theorem pow_le_four_choose (n : ℕ) :
    n ^ 4 ≤ 24 * n.choose 4 + 6 * n ^ 3 := by
  classical
  have hc := W251Sampling.card_collisions_le 4 n
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] at hc
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    W251Sampling.card_injectiveMaps] at hc
  have ht : n ^ 4 - n.descFactorial 4 ≤ 6 * n ^ 3 := hc
  have h : n ^ 4 ≤ n.descFactorial 4 + 6 * n ^ 3 := by omega
  simpa only [Nat.descFactorial_eq_factorial_mul_choose,
    show (4 : ℕ).factorial = 24 by decide] using h

/-- Probability that four independent draws are distinct, with a uniform collision loss. -/
theorem distinct_four_probability_lower {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) - 6 / n ≤ 24 * (n.choose 4 : ℝ) / (n : ℝ)^4 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n : ℝ)^4 ≤ 24 * (n.choose 4 : ℝ) + 6 * (n : ℝ)^3 := by
    exact_mod_cast pow_le_four_choose n
  apply (le_div_iff₀ (pow_pos hpos 4)).mpr
  have hx : (6 / (n : ℝ)) * (n : ℝ)^4 = 6 * (n : ℝ)^3 := by
    rw [show (n : ℝ)^4 = (n : ℝ) * (n : ℝ)^3 by ring, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
  rw [sub_mul, one_mul, hx]
  linarith only [h]

/-- A closed unordered lower threshold loses at most its relative collision error. -/
theorem ordered_defect_lower {n q : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    (large : t * (n.choose 4 : ℝ) ≤ (q : ℝ)) :
    t - 6 * t / (n : ℝ) ≤ 24 * (q : ℝ) / (n : ℝ)^4 := by
  calc
    _ = t * (1 - 6 / (n : ℝ)) := by ring
    _ ≤ t * (24 * (n.choose 4 : ℝ) / (n : ℝ)^4) :=
      mul_le_mul_of_nonneg_left (distinct_four_probability_lower hn) ht
    _ = 24 * (t * (n.choose 4 : ℝ)) / (n : ℝ)^4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left large (by norm_num))
      (by positivity)

/-- Explicit finite estimate, including equality at the unordered threshold. -/
theorem edge_density_bound {n : ℕ} (hn : 4 ≤ n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4)
    (large : (28 / 135 : ℝ) * (n.choose 4 : ℝ) ≤ ((W390.singleFour G).card : ℝ)) :
    edgeDensity G ≤ 5 / 9 + (877 / 255 : ℝ) / n := by
  have hpos : 0 < n := by omega
  have lo := ordered_defect_lower hpos (by norm_num : (0 : ℝ) ≤ 28 / 135) large
  have hi := W390SevenDensity.high_defect_bound hpos G hG hf
  have ordered : orderedEdgeProbability G ≤ 5 / 9 + (112 / 255 : ℝ) / n := by
    have h := lo.trans hi
    rw [div_eq_mul_inv (6 * (28 / 135 : ℝ)) (n : ℝ)] at h
    rw [div_eq_mul_inv (112 / 255 : ℝ) (n : ℝ)]
    nlinarith only [h, sq_nonneg (orderedEdgeProbability G - 5 / 9)]
  have collision := (edgeDensity_sub_orderedEdgeProbability (by omega : 3 ≤ n) hG).2
  calc
    edgeDensity G ≤ orderedEdgeProbability G + 3 / (n : ℝ) := by linarith only [collision]
    _ ≤ (5 / 9 + (112 / 255 : ℝ) / n) + 3 / (n : ℝ) := add_le_add_right ordered _
    _ = _ := by ring

/-- The H3 implication on its closed high-defect range. The cardinalities,
quantifier order and normalization are those of the registered H3. -/
theorem h3_large_defect :
    ∀ ε δ : ℝ, 0 < ε → (28 / 135 : ℝ) ≤ δ → ∀ᶠ n : ℕ in atTop,
      ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
      ¬ H.ContainsCompleteHypergraph 3 4 →
      δ * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) →
      (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) := by
  intro ε δ hε hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((877 / 255 : ℝ) / ε)
  filter_upwards [eventually_ge_atTop (max 4 N)] with n hn
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_right _ _).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n)
  have small : (877 / 255 : ℝ) / n ≤ ε := by
    apply (div_le_iff₀ hnR).mpr
    have hle : (877 / 255 : ℝ) / ε ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hnN)
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hle
  intro H hH hf large
  have ht : (28 / 135 : ℝ) * (n.choose 4 : ℝ) ≤ ((W390.singleFour H).card : ℝ) :=
    (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans large
  have bound := edge_density_bound hn4 H hH hf ht
  apply (div_le_iff₀ hc).mp
  change edgeDensity H ≤ 5 / 9 + ε
  linarith only [bound, small]

end W390UnorderedThreshold
