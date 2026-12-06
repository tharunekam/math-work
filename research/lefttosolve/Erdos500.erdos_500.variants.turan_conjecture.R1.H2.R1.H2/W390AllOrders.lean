import W390Canonical

namespace W390Canonical

open Filter

/-- Below the eventual threshold, this positive density cap forces the integer
count of bad four-sets to vanish. -/
theorem count_eq_zero_of_small_order {n N b : ℕ} (hn : n ≤ N)
    (hb : (b : ℝ) ≤ (1 / ((N : ℝ)^4 + 1)) * (n.choose 4 : ℝ)) : b = 0 := by
  have hden : 0 < (N : ℝ)^4 + 1 := by positivity
  have hchoose : (n.choose 4 : ℝ) ≤ (N : ℝ)^4 := by
    exact_mod_cast (Nat.choose_le_pow n 4).trans (pow_le_pow_left₀ (Nat.zero_le n) hn 4)
  have hprod : (b : ℝ) * ((N : ℝ)^4 + 1) ≤ (n.choose 4 : ℝ) :=
    (le_div_iff₀ hden).mp (hb.trans_eq (by rw [one_div, div_eq_mul_inv, mul_comm]))
  by_contra h
  have hpos : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hlow := mul_le_mul_of_nonneg_right hpos hden.le
  linarith only [hlow, hprod, hchoose]

/-- One tolerance works for every finite order, including orders below four.
Only the density of one-edge four-sets needs a smaller cap at small orders. -/
theorem simultaneous_induced_removal_all_orders (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (G : Finset (Finset (Fin n))),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
      ∃ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 ∧
        ¬ H.ContainsCompleteHypergraph 3 4 ∧
        (∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) ∧
        (((G \ H).card : ℝ) + ((H \ G).card : ℝ)) ≤ η * (n.choose 3 : ℝ) := by
  obtain ⟨δ₀, hδ₀, eventually_repair⟩ := simultaneous_induced_removal η hη
  obtain ⟨N, repair⟩ := eventually_atTop.mp eventually_repair
  let cap : ℝ := 1 / ((N : ℝ)^4 + 1)
  have hcap : 0 < cap := by dsimp [cap]; positivity
  refine ⟨min δ₀ cap, lt_min hδ₀ hcap, ?_⟩
  intro n G hG hfree hbad
  have hnonneg : (0 : ℝ) ≤ n.choose 4 := Nat.cast_nonneg _
  by_cases hn : N ≤ n
  · exact repair n hn G hG hfree
      (hbad.trans (mul_le_mul_of_nonneg_right (min_le_left δ₀ cap) hnonneg))
  · have hzero := count_eq_zero_of_small_order (show n ≤ N by omega)
      (hbad.trans (mul_le_mul_of_nonneg_right (min_le_right δ₀ cap) hnonneg))
    refine ⟨G, hG, hfree, ?_, ?_⟩
    · intro S hS hsingle
      have hmem : S ∈ W390.singleFour G := W390.mem_singleFour.mpr ⟨hS, hsingle⟩
      have hpos := Finset.card_pos.mpr ⟨S, hmem⟩
      omega
    · simpa using mul_nonneg hη.le (Nat.cast_nonneg (n.choose 3) : (0 : ℝ) ≤ n.choose 3)

end W390Canonical
