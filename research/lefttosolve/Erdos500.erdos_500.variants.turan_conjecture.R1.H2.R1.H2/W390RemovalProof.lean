import W390CleanRepair
import W390RefinedTable
import Mathlib.Data.Nat.Choose.Bounds

namespace W390RemovalProof

open W390Representatives Filter

/-- Integer block sizes equivalent to a positive fixed proportion of the host. -/
theorem block_scale (K D n : ℕ) (hKD : K < D) (hn : 2*D ≤ n) :
    0 < n / D ∧ K * (n / D) < n ∧ (n/D)*D ≤ n ∧ n ≤ (2*D)*(n/D) := by
  have hD : 0 < D := by omega
  have hs : 0 < n/D := Nat.div_pos (by omega) hD
  have hmul := Nat.div_mul_le_self n D
  have hstrict := Nat.mul_lt_mul_of_pos_right hKD hs
  have hr := Nat.mod_lt n hD
  have hd := Nat.mod_add_div n D
  have hle := Nat.mul_le_mul_left D (show 1 ≤ n/D by omega)
  refine ⟨hs, ?_, hmul, ?_⟩
  · exact hstrict.trans_le (by simpa only [Nat.mul_comm D _] using hmul)
  · nlinarith only [hr, hd, hle]

private theorem few_relative_to_block (n D s b : ℕ) (hD : 0 < D) (hs : 0 < s)
    (hn : n ≤ (2*D)*s) (h : (b : ℝ) ≤
      (1 / (8*(2*(D:ℝ))^4)) * (n.choose 4 : ℝ)) :
    4*(b:ℝ) < (s:ℝ)^4 := by
  let A : ℝ := 2*(D:ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : (n.choose 4 : ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast Nat.choose_le_pow n 4
  have hn' : (n : ℝ) ≤ A*(s:ℝ) := by dsimp [A]; exact_mod_cast hn
  have hpow := pow_le_pow_left₀ (show 0 ≤ (n:ℝ) by positivity) hn' 4
  have hp : 0 ≤ 1 / (8*A^4) := by positivity
  have hb : (b:ℝ) ≤ (s:ℝ)^4/8 := by
    calc
      (b:ℝ) ≤ (1/(8*A^4))*(n.choose 4 : ℝ) := h
      _ ≤ (1/(8*A^4))*(A*(s:ℝ))^4 := mul_le_mul_of_nonneg_left (hc.trans hpow) hp
      _ = _ := by rw [mul_pow]; field_simp [hA.ne'] <;> ring
  have sp : 0 < (s:ℝ)^4 := by positivity
  linarith

/-- A uniformly bounded vertex table with arbitrarily small error yields the exact
registered induced-removal statement. -/
theorem removal_of_boundedApproximation (approx : W390Approximation.BoundedApproximation) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
      ¬ G.ContainsCompleteHypergraph 3 4 →
      ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 ∧
        ¬ H.ContainsCompleteHypergraph 3 4 ∧
        (∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) ∧
        (((G \ H).card : ℝ) + ((H \ G).card : ℝ)) ≤ η * (n.choose 3 : ℝ) := by
  classical
  intro η hη
  obtain ⟨K, δ₀, hδ₀, N, approximate⟩ := approx (η/32) (by positivity)
  obtain ⟨A, hA⟩ := exists_nat_gt (8*(9*(K:ℝ)+3)/η)
  let D := A + K + 1
  have hKD : K < D := by dsimp [D]; omega
  have hD : 0 < D := by omega
  have hAD : (A:ℝ) ≤ (D:ℝ) := by exact_mod_cast (show A ≤ D by dsimp [D]; omega)
  have scale : 9*(K:ℝ)+3 < (η/8)*(D:ℝ) := by
    have q := (div_lt_iff₀ hη).mp hA
    nlinarith only [q, mul_le_mul_of_nonneg_left hAD hη.le]
  let δ₁ : ℝ := 1 / (8*(2*(D:ℝ))^4)
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2*D),
    eventually_ge_atTop 6] with n hnN hnD hn6
  intro G hG hfree hbad
  have nonneg : 0 ≤ (n.choose 4 : ℝ) := by positivity
  have h0 := hbad.trans (mul_le_mul_of_nonneg_right (min_le_left δ₀ δ₁) nonneg)
  have h1 := hbad.trans (mul_le_mul_of_nonneg_right (min_le_right δ₀ δ₁) nonneg)
  obtain ⟨c, T, ht⟩ := approximate n hnN G hG hfree h0
  let s := n/D
  obtain ⟨hs, hKs, hsD, hns⟩ := block_scale K D n hKD hnD
  have hcard : Fintype.card (Fin K)*s < Fintype.card (Fin n) := by simpa [s] using hKs
  obtain ⟨P, f, old, E, he, same, bounds⟩ := W390Blocks.balanced_refinement c s hs hcard
  simp only [Fintype.card_fin] at he bounds
  let table := fun i j k : ↥P => ((T (old i) (old j) (old k)).toNat : ℝ)
  apply W390CleanRepair.repair_of_balanced_table hn6 η hη G hG hfree f s (s+K*s) hs
    (fun i => (bounds i).1) (fun i => (bounds i).2) table
  · exact few_relative_to_block n D s _ hD hs hns h1
  · have hr := W390RefinedTable.refined_error G c f old T E same
    simp only [Fintype.card_fin] at hr
    have eR : (E.card:ℝ) ≤ (K:ℝ)*(s:ℝ) := by exact_mod_cast he
    have nR : (s:ℝ)*(D:ℝ) ≤ (n:ℝ) := by exact_mod_cast hsD
    have snon : 0 ≤ (s:ℝ) := by positivity
    have errscale : (9*(K:ℝ)+3)*(s:ℝ) ≤ (η/8)*(n:ℝ) := by
      calc
        _ ≤ ((η/8)*(D:ℝ))*(s:ℝ) := mul_le_mul_of_nonneg_right scale.le snon
        _ = (η/8)*((s:ℝ)*(D:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left nR (by positivity)
    have eCost := mul_le_mul_of_nonneg_left eR (show 0 ≤ 3*(n:ℝ)^2 by positivity)
    have fixed := mul_le_mul_of_nonneg_left errscale (show 0 ≤ (n:ℝ)^2 by positivity)
    have strict : 0 < η*(n:ℝ)^3 := by positivity
    dsimp only [table]
    push_cast
    nlinarith only [hr, ht, eCost, fixed, strict]

end W390RemovalProof
