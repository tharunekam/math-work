import W390Supersaturation
import W390UnorderedThreshold

/-! The remaining interval for the one-edge density of a dense tetrahedron-free host. -/

namespace W390DefectWindow

open W251Limit W390RobustStability

/-- Both endpoints use independent ordered vertex samples. The displacement x is
the ordered edge density minus five ninths. -/
theorem window {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    let x := orderedEdgeProbability G - 5 / 9
    (40 / 213) * x + (24 / 71) * x^2 ≤ orderedDefect G ∧
      orderedDefect G ≤ 28 / 135 - (17 / 6) * x - (24 / 5) * x^2 := by
  constructor
  · exact W390Supersaturation.convex_defect_lower hn G hG hf
  · have h := W390SevenDensity.high_defect_bound hn G hG hf
    unfold orderedDefect
    nlinarith only [h]

/-- Eliminate the defect count to obtain a polynomial bound at every positive order. -/
theorem edge_polynomial {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    10944 * (orderedEdgeProbability G)^2 ≤ 5725 * orderedEdgeProbability G + 639 := by
  obtain ⟨lower, upper⟩ := window hn G hG hf
  nlinarith only [lower, upper]

/-- Four distinct draws form a subset of all four ordered draws. -/
private theorem four_factorial_choose_le (n : ℕ) : 24 * n.choose 4 ≤ n^4 := by
  have h := Finset.card_le_card (Finset.subset_univ (W251Sampling.injectiveMaps 4 n))
  simpa only [W251Sampling.card_injectiveMaps, Nat.descFactorial_eq_factorial_mul_choose,
    show (4 : ℕ).factorial = 24 by decide, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h

noncomputable def lowerThreshold (t : ℝ) : ℝ := (40 / 213) * t + (24 / 71) * t^2

/-- The low-defect implication uses unordered quartet counts. -/
theorem low_defect {n : ℕ} (hn : 0 < n) (t : ℝ) (ht : 0 ≤ t) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (hf : ¬ G.ContainsCompleteHypergraph 3 4)
    (few : ((W390.singleFour G).card : ℝ) ≤ lowerThreshold t * (n.choose 4 : ℝ)) :
    orderedEdgeProbability G ≤ 5 / 9 + t := by
  let g := orderedEdgeProbability G
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : 24 * (n.choose 4 : ℝ) ≤ (n : ℝ)^4 := by exact_mod_cast four_factorial_choose_le n
  have nonneg : 0 ≤ lowerThreshold t := by unfold lowerThreshold; positivity
  have small : orderedDefect G ≤ lowerThreshold t := by
    apply (div_le_iff₀ (pow_pos pos 4)).mpr
    calc
      24 * ((W390.singleFour G).card : ℝ) ≤ 24 * (lowerThreshold t * (n.choose 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left few (by norm_num)
      _ = lowerThreshold t * (24 * (n.choose 4 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc nonneg
  have force : lowerThreshold (g - 5 / 9) ≤ orderedDefect G :=
    W390Supersaturation.convex_defect_lower hn G hG hf
  by_contra! above
  have hx : t < g - 5 / 9 := by change 5 / 9 + t < g at above; linarith only [above]
  have same : 0 < (g - 5 / 9 - t) * (g - 5 / 9 + t) :=
    mul_pos (by linarith only [hx]) (by linarith only [ht, hx])
  unfold lowerThreshold at force small
  nlinarith only [small, force, same, hx]

/-- It suffices to establish the remaining density bound on an explicit open interval
of unordered quartet counts. The left and right endpoints are covered. -/
theorem unrestricted_of_middle
    (middle : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
        ¬ G.ContainsCompleteHypergraph 3 4 →
        lowerThreshold (ε / 2) * (n.choose 4 : ℝ) < ((W390.singleFour G).card : ℝ) →
        ((W390.singleFour G).card : ℝ) < (28 / 135) * (n.choose 4 : ℝ) →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
        ¬ G.ContainsCompleteHypergraph 3 4 →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε)
  filter_upwards [Filter.eventually_ge_atTop (max 4 N), middle ε hε,
    W390UnorderedThreshold.h3_large_defect ε (28/135) hε le_rfl] with n hn mid high
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_right _ _).trans hn
  have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have small : 3 / (n : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ pos).mpr
    have h : (6 : ℝ) / ε ≤ n := hN.le.trans (by exact_mod_cast hnN)
    nlinarith only [(div_le_iff₀ hε).mp h]
  intro G hG hf
  by_cases hi : (28 / 135) * (n.choose 4 : ℝ) ≤ ((W390.singleFour G).card : ℝ)
  · exact high G hG hf hi
  by_cases lo : ((W390.singleFour G).card : ℝ) ≤ lowerThreshold (ε / 2) * (n.choose 4 : ℝ)
  · have bound := low_defect (by omega : 0 < n) (ε / 2) (by positivity) G hG hf lo
    have err := (edgeDensity_sub_orderedEdgeProbability (by omega : 3 ≤ n) hG).2
    have choosePos : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ n)
    apply (div_le_iff₀ choosePos).mp
    change edgeDensity G ≤ 5 / 9 + ε
    linarith only [bound, err, small]
  · exact mid G hG hf (lt_of_not_ge lo) (lt_of_not_ge hi)

end W390DefectWindow
