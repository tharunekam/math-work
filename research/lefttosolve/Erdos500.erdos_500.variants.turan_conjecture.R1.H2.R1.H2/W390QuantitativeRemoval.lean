import W390RemovalProof
import W390BalancedParameters

namespace W390QuantitativeRemoval

open W390BalancedParameters W390Representatives

/-- At the explicit balanced density, four times the violation count is
strictly smaller than the fourth power of the minimum block size. -/
theorem four_count_at_balanced_density {K n s b : ℕ} {η : ℝ} (hs : 0 < s)
    (hn : n ≤ (2 * blockDenominator K η) * s)
    (hb : (b : ℝ) ≤ balancedDensity K η * (n.choose 4 : ℝ)) :
    4 * (b : ℝ) < (s : ℝ)^4 := by
  let A : ℝ := 2 * (blockDenominator K η : ℝ)
  have hD : 0 < blockDenominator K η := (Nat.zero_le K).trans_lt (label_count_lt K η)
  have hA : 0 < A := by dsimp [A]; positivity
  have hcast : (n : ℝ) ≤ A * (s : ℝ) := by dsimp [A]; exact_mod_cast hn
  have hchoose : (n.choose 4 : ℝ) ≤ (n : ℝ)^4 := by exact_mod_cast Nat.choose_le_pow n 4
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hcast 4
  have hsmall : (b : ℝ) ≤ (s : ℝ)^4 / 8 := by
    calc
      (b : ℝ) ≤ (1 / (8*A^4)) * (n.choose 4 : ℝ) := hb
      _ ≤ (1 / (8*A^4)) * (A*(s : ℝ))^4 :=
        mul_le_mul_of_nonneg_left (hchoose.trans hp) (by positivity)
      _ = _ := by rw [mul_pow]; field_simp [hA.ne']; ring
  have hpos : 0 < (s : ℝ)^4 := by positivity
  linarith only [hsmall, hpos]

/-- A fixed bounded-table approximation supplies explicit simultaneous-removal
parameters. The approximation error is measured on ordered triples. -/
theorem removal_with_explicit_parameters (K N : ℕ) (δ₀ η : ℝ) (hδ₀ : 0 < δ₀)
    (hη : 0 < η)
    (approximate : ∀ n : ℕ, N ≤ n → ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      ((W390.singleFour G).card : ℝ) ≤ δ₀ * (n.choose 4 : ℝ) →
      ∃ c : Fin n → Fin K, ∃ T : Fin K → Fin K → Fin K → Bool,
        (W390AnchorBlocks.tripleError (W390Quartets.color G)
          (fun a b d => T (c a) (c b) (c d)) : ℝ) ≤ (η/32) * (n : ℝ)^3) :
    0 < min δ₀ (balancedDensity K η) ∧
    ∀ n : ℕ, max N (max (2 * blockDenominator K η) 6) ≤ n →
      ∀ G : Finset (Finset (Fin n)),
        G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
        ((W390.singleFour G).card : ℝ) ≤ min δ₀ (balancedDensity K η) * (n.choose 4 : ℝ) →
        ∃ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 ∧
          ¬ H.ContainsCompleteHypergraph 3 4 ∧
          (∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) ∧
          (((G \ H).card : ℝ) + ((H \ G).card : ℝ)) ≤ η * (n.choose 3 : ℝ) := by
  classical
  let D := blockDenominator K η
  have hKD : K < D := label_count_lt K η
  have hD : 0 < D := (Nat.zero_le K).trans_lt hKD
  have hscale : 9*(K : ℝ)+3 < (η/8)*(D : ℝ) := by
    have hq : 8*(9*(K : ℝ)+3)/η < (D : ℝ) := by
      dsimp only [D, blockDenominator]
      push_cast
      linarith only [Nat.lt_floor_add_one (8*(9*(K : ℝ)+3)/η),
        (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    nlinarith only [(div_lt_iff₀ hη).mp hq]
  have hdensity : 0 < balancedDensity K η := by
    change 0 < 1 / (8 * (2 * (D : ℝ))^4)
    positivity
  refine ⟨lt_min hδ₀ hdensity, ?_⟩
  intro n hn G hG hfree hbad
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have htail : max (2*D) 6 ≤ n := (le_max_right _ _).trans hn
  have hnD : 2*D ≤ n := (le_max_left _ _).trans htail
  have hn6 : 6 ≤ n := (le_max_right _ _).trans htail
  have nonneg : (0 : ℝ) ≤ n.choose 4 := Nat.cast_nonneg _
  have h0 := hbad.trans (mul_le_mul_of_nonneg_right (min_le_left δ₀ _) nonneg)
  have h1 := hbad.trans (mul_le_mul_of_nonneg_right (min_le_right δ₀ _) nonneg)
  obtain ⟨c, T, ht⟩ := approximate n hnN G hG hfree h0
  let s := n/D
  obtain ⟨hs, hKs, hsD, hns⟩ := W390RemovalProof.block_scale K D n hKD hnD
  have hcard : Fintype.card (Fin K)*s < Fintype.card (Fin n) := by simpa [s] using hKs
  obtain ⟨P, f, old, E, he, same, bounds⟩ := W390Blocks.balanced_refinement c s hs hcard
  simp only [Fintype.card_fin] at he bounds
  let table := fun i j k : ↥P => ((T (old i) (old j) (old k)).toNat : ℝ)
  apply W390CleanRepair.repair_of_balanced_table hn6 η hη G hG hfree f s (s+K*s) hs
    (fun i => (bounds i).1) (fun i => (bounds i).2) table
  · exact four_count_at_balanced_density (K := K) (η := η) hs hns h1
  · have hr := W390RefinedTable.refined_error G c f old T E same
    simp only [Fintype.card_fin] at hr
    have eR : (E.card : ℝ) ≤ (K : ℝ)*(s : ℝ) := by exact_mod_cast he
    have nR : (s : ℝ)*(D : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsD
    have errscale : (9*(K : ℝ)+3)*(s : ℝ) ≤ (η/8)*(n : ℝ) := by
      calc
        _ ≤ ((η/8)*(D : ℝ))*(s : ℝ) :=
          mul_le_mul_of_nonneg_right hscale.le (Nat.cast_nonneg s)
        _ = (η/8)*((s : ℝ)*(D : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left nR (by positivity)
    have eCost := mul_le_mul_of_nonneg_left eR (show 0 ≤ 3*(n : ℝ)^2 by positivity)
    have fixed := mul_le_mul_of_nonneg_left errscale (sq_nonneg (n : ℝ))
    have strict : 0 < η*(n : ℝ)^3 := by positivity
    dsimp only [table]
    push_cast
    nlinarith only [hr, ht, eCost, fixed, strict]

end W390QuantitativeRemoval
