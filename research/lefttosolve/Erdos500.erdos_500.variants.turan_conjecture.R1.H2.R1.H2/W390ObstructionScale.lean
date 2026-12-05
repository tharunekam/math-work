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
    6 * (n.choose 3 : ℝ) < (n : ℝ)^3 ∧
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

/-- A template can be uniformly enlarged, preserving its quartic defect count
and a cubic lower bound on the distance from every clean graph. -/
def ScaledWitness (D P E : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ n : ℕ, n = k*D ∧ ∃ G : Finset (Finset (Fin n)),
    G ⊆ Finset.univ.powersetCard 3 ∧ ¬ G.ContainsCompleteHypergraph 3 4 ∧
    (W390.singleFour G).card = k^4*P ∧
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
      W390Structure.Clean H → k^3*E ≤ (G \ H).card + (H \ G).card

/-- A uniform family at arbitrarily large orders rules out a threshold
strictly above its limiting bad-quartet density. -/
private theorem necessary_counts_aux (D P E : ℕ) (hD : 0 < D) (family : ScaledWitness D P E)
    (η δ : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (valid : ValidAt η δ)
    (edit : η*(D : ℝ)^3 ≤ 6*(E : ℝ)) (strict : 0 < η ∨ η*(D : ℝ)^3 < 6*(E : ℝ)) :
    δ*(D : ℝ)^4 ≤ 24*(P : ℝ) := by
  by_contra! large
  have gap : 0 < δ*(D : ℝ)^4 - 24*(P : ℝ) := sub_pos.mpr large
  obtain ⟨N, after⟩ := Filter.eventually_atTop.1 valid
  obtain ⟨T, hT⟩ := exists_nat_gt (6*δ*(D : ℝ)^3 / (δ*(D : ℝ)^4 - 24*(P : ℝ)))
  let k := T+N+4
  have hk : 0 < k := by dsimp [k]; omega
  obtain ⟨n, product, G, uniform, free, bad, far⟩ := family k hk
  have hkn : k ≤ n := by
    rw [product]
    simpa only [mul_one] using Nat.mul_le_mul_left k (show 1 ≤ D by omega)
  have hnN : N ≤ n := le_trans (show N ≤ k by dsimp [k]; omega) hkn
  have hn4 : 4 ≤ n := le_trans (show 4 ≤ k by dsimp [k]; omega) hkn
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnR : (n : ℝ) = (k : ℝ) * (D : ℝ) := by exact_mod_cast product
  have tk : (T : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show T ≤ k by dsimp [k]; omega)
  have late := (div_lt_iff₀ gap).mp (hT.trans_le tk)
  have scaled := mul_lt_mul_of_pos_right late (pow_pos hkR 3)
  obtain ⟨upper, lower⟩ := choose_bounds n hn4
  have count4 := mul_le_mul_of_nonneg_left lower hδ
  rw [hnR] at upper count4
  have fits : ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) := by
    rw [bad, Nat.cast_mul, Nat.cast_pow]
    nlinarith only [scaled, count4]
  obtain ⟨H, hH, hfree, hsingle, cheap⟩ := after n hnN G uniform free fits
  have costly : (k : ℝ)^3*(E : ℝ) ≤ ((G \ H).card : ℝ) + ((H \ G).card : ℝ) := by
    exact_mod_cast far H hH ⟨hfree, hsingle⟩
  rcases strict with pos | less
  · have count3 := mul_lt_mul_of_pos_left upper pos
    have incompatible := mul_le_mul_of_nonneg_right edit (pow_nonneg hkR.le 3)
    nlinarith only [costly, cheap, count3, incompatible]
  · have count3 := mul_le_mul_of_nonneg_left upper.le hη
    have incompatible := mul_lt_mul_of_pos_right less (pow_pos hkR 3)
    nlinarith only [costly, cheap, count3, incompatible]

/-- A uniform family at arbitrarily large orders rules out a threshold
strictly above its limiting bad-quartet density. -/
theorem necessary_counts (D P E : ℕ) (hD : 0 < D) (family : ScaledWitness D P E)
    (η δ : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (valid : ValidAt η δ)
    (edit : η*(D : ℝ)^3 < 6*(E : ℝ)) :
    δ*(D : ℝ)^4 ≤ 24*(P : ℝ) :=
  necessary_counts_aux D P E hD family η δ hη hδ valid edit.le (Or.inr edit)

/-- At positive edit tolerance, the strict finite binomial inequality also excludes
a density above the limiting defect fraction at the endpoint of the edit budget. -/
theorem necessary_counts_endpoint (D P E : ℕ) (hD : 0 < D) (family : ScaledWitness D P E)
    (η δ : ℝ) (hη : 0 < η) (hδ : 0 ≤ δ) (valid : ValidAt η δ)
    (edit : η*(D : ℝ)^3 ≤ 6*(E : ℝ)) :
    δ*(D : ℝ)^4 ≤ 24*(P : ℝ) :=
  necessary_counts_aux D P E hD family η δ hη.le hδ valid edit (Or.inl hη)

/-- The equal-weight nine-vertex obstruction specialized to its two class sizes. -/
theorem necessary_profile (q M : ℕ) (hq : 0 < q) (hqM : q ≤ M)
    (η δ : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (valid : ValidAt η δ)
    (edit : η * ((4*q+5*M : ℕ) : ℝ)^3 < 6*(q : ℝ)*(M : ℝ)^2) :
    δ * ((4*q+5*M : ℕ) : ℝ)^4 ≤ 24*(q : ℝ)^4 := by
  have family : ScaledWitness (4*q+5*M) (q^4) (q*M^2) := by
    intro k hk
    obtain ⟨G, uniform, free, bad, far⟩ := W390AnchoredBlowup.exists_host (k*q) (k*M)
      (Nat.mul_pos hk hq) (Nat.mul_le_mul_left k hqM)
    refine ⟨4*(k*q)+5*(k*M), by ring, G, uniform, free, bad.trans (by ring), ?_⟩
    intro H hH clean
    calc
      k^3*(q*M^2) = (k*q)*(k*M)^2 := by ring
      _ ≤ _ := far H hH clean
  have result := necessary_counts (4*q+5*M) (q^4) (q*M^2) (by omega) family η δ hη hδ valid
    (by simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using edit)
  simpa only [Nat.cast_pow] using result

end W390ObstructionScale
