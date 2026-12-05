import W390AnchoredBlowup

/-! Necessary inequalities for the registered simultaneous-removal threshold. -/

namespace W390ObstructionScale

open Filter

/-- One parameter pair satisfies the eventual repair implication in the registered H2. -/
def ValidAt (η δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
    ¬ G.ContainsCompleteHypergraph 3 4 →
    ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
    ∃ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 ∧
      ¬ H.ContainsCompleteHypergraph 3 4 ∧
      (∀ S : Finset (Fin n), S.card = 4 → (H.hypergraphInduce S).card ≠ 1) ∧
      ((G \ H).card : ℝ) + ((H \ G).card : ℝ) ≤ η * (n.choose 3 : ℝ)

private theorem choose_bounds (n : ℕ) (hn : 4 ≤ n) :
    6 * (n.choose 3 : ℝ) ≤ (n : ℝ)^3 ∧
    (n : ℝ)^4 - 6*(n : ℝ)^3 ≤ 24 * (n.choose 4 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n-4, by omega⟩
  have three : (m+2)*((m+3)*((m+4)*1)) = 6*(m+4).choose 3 :=
    Nat.descFactorial_eq_factorial_mul_choose (m+4) 3
  have four : (m+1)*((m+2)*((m+3)*((m+4)*1))) = 24*(m+4).choose 4 :=
    Nat.descFactorial_eq_factorial_mul_choose (m+4) 4
  have a := congrArg (fun x : ℕ => (x : ℝ)) three
  have b := congrArg (fun x : ℕ => (x : ℝ)) four
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast at a b ⊢
  constructor <;> nlinarith only [a, b, hm, sq_nonneg (m : ℝ)]

/-- The nine-vertex obstruction can be scaled beyond every order cutoff.
The strict edit inequality forces the non-strict bad-quartet bound. -/
theorem necessary_profile (q M : ℕ) (hq : 0 < q) (hqM : q ≤ M)
    (η δ : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (valid : ValidAt η δ)
    (edit : η * ((4*q+5*M : ℕ) : ℝ)^3 < 6*(q : ℝ)*(M : ℝ)^2) :
    δ * ((4*q+5*M : ℕ) : ℝ)^4 ≤ 24*(q : ℝ)^4 := by
  let D := 4*q + 5*M
  change δ * (D : ℝ)^4 ≤ 24*(q : ℝ)^4
  change η * (D : ℝ)^3 < 6*(q : ℝ)*(M : ℝ)^2 at edit
  by_contra! large
  have gap : 0 < δ*(D : ℝ)^4 - 24*(q : ℝ)^4 := sub_pos.mpr large
  obtain ⟨N, after⟩ := Filter.eventually_atTop.1 valid
  obtain ⟨T, hT⟩ := exists_nat_gt (6*δ*(D : ℝ)^3 / (δ*(D : ℝ)^4 - 24*(q : ℝ)^4))
  let k := T+N+4
  let n := 4*(k*q) + 5*(k*M)
  have hk : 0 < k := by dsimp [k]; omega
  have hD : 1 ≤ D := by dsimp [D]; omega
  have product : n = k*D := by dsimp [n, D]; ring
  have hkn : k ≤ n := by
    rw [product]
    simpa only [mul_one] using Nat.mul_le_mul_left k hD
  have hnN : N ≤ n := le_trans (show N ≤ k by dsimp [k]; omega) hkn
  have hn4 : 4 ≤ n := le_trans (show 4 ≤ k by dsimp [k]; omega) hkn
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnR : (n : ℝ) = (k : ℝ) * (D : ℝ) := by exact_mod_cast product
  have tk : (T : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show T ≤ k by dsimp [k]; omega)
  have late := (div_lt_iff₀ gap).mp (hT.trans_le tk)
  have scaled := mul_lt_mul_of_pos_right late (pow_pos hkR 3)
  obtain ⟨upper, lower⟩ := choose_bounds n hn4
  have count4 := mul_le_mul_of_nonneg_left lower hδ
  have count3 := mul_le_mul_of_nonneg_left upper hη
  rw [hnR] at count3 count4
  obtain ⟨G, uniform, free, bad, far⟩ := W390AnchoredBlowup.exists_host (k*q) (k*M)
    (Nat.mul_pos hk hq) (Nat.mul_le_mul_left k hqM)
  have fits : ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) := by
    rw [bad]
    push_cast
    nlinarith only [scaled, count4]
  obtain ⟨H, hH, hfree, hsingle, cheap⟩ := after n hnN G uniform free fits
  have costly : (k : ℝ)*(q : ℝ)*((k : ℝ)*(M : ℝ))^2 ≤
      ((G \ H).card : ℝ) + ((H \ G).card : ℝ) := by exact_mod_cast far H hH ⟨hfree, hsingle⟩
  have incompatible := mul_lt_mul_of_pos_right edit (pow_pos hkR 3)
  nlinarith only [costly, cheap, count3, incompatible]

end W390ObstructionScale
