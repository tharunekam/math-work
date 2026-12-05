import W251Complement

/-! # From ordered edge probability to the restricted tetrahedron density bound -/

noncomputable section

namespace W251Limit

open Filter W251Complement

/-- Edge density under a uniform choice of three distinct vertices. -/
def edgeDensity {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  (H.card : ℝ) / (n.choose 3 : ℝ)

/-- Edge probability for three independent uniform draws, with repeats rejected. -/
def orderedEdgeProbability {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  6 * (H.card : ℝ) / (n : ℝ) ^ 3

theorem six_mul_choose_three (n : ℕ) (hn : 3 ≤ n) :
    6 * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h : (m + 1) * ((m + 2) * ((m + 3) * 1)) = 6 * (m + 3).choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
  have hr := congrArg (fun x : ℕ => (x : ℝ)) h
  push_cast at hr ⊢
  nlinarith only [hr]

theorem edgeDensity_bounds {n : ℕ} (hn : 3 ≤ n) {H : Finset (Finset (Fin n))}
    (hH : H ⊆ Finset.univ.powersetCard 3) :
    0 ≤ edgeDensity H ∧ edgeDensity H ≤ 1 := by
  have hc : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hb : H.card ≤ n.choose 3 := by
    simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card hH
  constructor
  · unfold edgeDensity
    positivity
  · unfold edgeDensity
    apply (div_le_iff₀ hc).mpr
    simpa only [one_mul] using (show (H.card : ℝ) ≤ (n.choose 3 : ℝ) by exact_mod_cast hb)

/-- Rejecting repeated vertices loses at most the probability that some pair agrees. -/
theorem edgeDensity_sub_orderedEdgeProbability {n : ℕ} (hn : 3 ≤ n)
    {H : Finset (Finset (Fin n))} (hH : H ⊆ Finset.univ.powersetCard 3) :
    0 ≤ edgeDensity H - orderedEdgeProbability H ∧
      edgeDensity H - orderedEdgeProbability H ≤ 3 / (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc : (0 : ℝ) < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hp : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn0 _
  obtain ⟨hd0, hd1⟩ := edgeDensity_bounds hn hH
  have hcount : edgeDensity H * (n.choose 3 : ℝ) = (H.card : ℝ) :=
    div_mul_cancel₀ _ hc.ne'
  have hpoly : 0 ≤ 3 * (n : ℝ) ^ 2 - 2 * n := by
    nlinarith only [mul_nonneg hn0.le (show 0 ≤ 3 * (n : ℝ) - 2 by linarith)]
  have heq : (edgeDensity H - orderedEdgeProbability H) * (n : ℝ) ^ 3 =
      edgeDensity H * (3 * (n : ℝ) ^ 2 - 2 * n) := by
    rw [sub_mul, orderedEdgeProbability, div_mul_cancel₀ _ hp.ne', ← hcount]
    have hx := congrArg (fun x : ℝ => edgeDensity H * x) (six_mul_choose_three n hn)
    nlinarith only [hx]
  constructor
  · apply le_of_not_gt
    intro hneg
    have h := mul_neg_of_neg_of_pos hneg hp
    rw [heq] at h
    exact (not_lt_of_ge (mul_nonneg hd0 hpoly)) h
  · apply le_of_not_gt
    intro hlarge
    have h := mul_lt_mul_of_pos_right hlarge hp
    have hratio : 3 / (n : ℝ) * (n : ℝ) ^ 3 = 3 * (n : ℝ) ^ 2 := by
      field_simp [hn0.ne']
      ring
    rw [hratio, heq] at h
    have hu := mul_le_mul_of_nonneg_right hd1 hpoly
    nlinarith only [h, hu, hn0.le]

/-- A uniform finite estimate with a constant independent of the hypergraph. -/
def FiniteLower (C : ℝ) : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ H : Finset (Finset (Fin n)),
    H ⊆ Finset.univ.powersetCard 3 → AvoidsZeroThree H →
      4 / 9 ≤ edgeDensity H + C / (n : ℝ)

theorem finiteLower_of_ordered {C : ℝ}
    (h : ∀ n : ℕ, 6 ≤ n → ∀ H : Finset (Finset (Fin n)),
      H ⊆ Finset.univ.powersetCard 3 → AvoidsZeroThree H →
        4 / 9 ≤ orderedEdgeProbability H + C / (n : ℝ)) :
    FiniteLower C := by
  intro n hn H hH ha
  have hgap := (edgeDensity_sub_orderedEdgeProbability (by omega : 3 ≤ n) hH).1
  linarith [h n hn H hH ha]

theorem upper_of_normalized_lower (C : ℝ) (hlower : FiniteLower C) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) := by
  apply upper_of_lower
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop (max 6 N)] with n hn
  intro H hH ha
  have hn6 : 6 ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < (n.choose 3 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 3 ≤ n by omega)
  have hth : C / ε ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hnN)
  have herror : C / (n : ℝ) ≤ ε := by
    apply (div_le_iff₀ hn0).mpr
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hth
  have h := hlower n hn6 H hH ha
  unfold edgeDensity at h
  apply (le_div_iff₀ hc).mp
  linarith

end W251Limit
