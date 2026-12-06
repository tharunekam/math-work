module

public import HigherVegaWeightTriangle

/-! The exact extremal bound of the specified three-way choice of policy. -/

@[expose] public section

namespace HigherVegaWeightTriangle.Sharp
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def matchingMargin (i a b d : ℝ) :=
  65*(totalMass i a b d)^2 - 3364*matchingUpper i a b d

def intervalMargin (i a b d : ℝ) :=
  65*(totalMass i a b d)^2 - 3364*intervalUpper i a b d

def parityMargin (i a b d : ℝ) :=
  65*(totalMass i a b d)^2 - 3364*parityUpper i a b d

private theorem binary_positive {a d A B D : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hne : 0 < a ∨ 0 < d)
    (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 < D) :
    0 < A*a^2 + B*(a*d) + D*d^2 := by
  have aa := mul_nonneg hA.le (sq_nonneg a)
  have ad := mul_nonneg hB (mul_nonneg ha hd)
  have dd := mul_nonneg hD.le (sq_nonneg d)
  rcases hne with h | h
  · have hp := mul_pos hA (pow_pos h 2)
    linarith only [hp, ad, dd]
  · have hp := mul_pos hD (pow_pos h 2)
    linarith only [aa, ad, hp]

private theorem ternary_positive {a d v A B D E F G : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hv : 0 ≤ v) (hne : 0 < a ∨ 0 < d ∨ 0 < v)
    (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 < D) (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 < G) :
    0 < A*a^2 + B*(a*d) + D*d^2 + E*(a*v) + F*(d*v) + G*v^2 := by
  have aa := mul_nonneg hA.le (sq_nonneg a)
  have ad := mul_nonneg hB (mul_nonneg ha hd)
  have dd := mul_nonneg hD.le (sq_nonneg d)
  have av := mul_nonneg hE (mul_nonneg ha hv)
  have dv := mul_nonneg hF (mul_nonneg hd hv)
  have vv := mul_nonneg hG.le (sq_nonneg v)
  rcases hne with h | h | h
  · have hp := mul_pos hA (pow_pos h 2)
    linarith only [hp, ad, dd, av, dv, vv]
  · have hp := mul_pos hD (pow_pos h 2)
    linarith only [aa, ad, hp, av, dv, vv]
  · have hp := mul_pos hG (pow_pos h 2)
    linarith only [aa, ad, dd, av, dv, hp]

theorem matching_zero_positive (k a d : ℝ)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d) 
    (hne : 0 < a ∨ 0 < d) : 0 < matchingMargin (3+k) a 0 d := by
  have hs : 0 < 288 * matchingMargin (3+k) a 0 d := by
    rw [show 288 * matchingMargin (3+k) a 0 d =
      (1198080 + 898560*k + 168480*k^2)*a^2 +
      (11788416 + 8753472*k + 1579392*k^2)*(a*d) +
      (4141440 + 3091392*k + 567648*k^2)*d^2 by
        unfold matchingMargin matchingUpper totalMass coreMass
        ring]
    apply binary_positive ha hd hne <;> positivity
  linarith only [hs]

theorem matching_switch_positive (k a d : ℝ)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d) 
    (hne : 0 < a ∨ 0 < d) : 0 < matchingMargin (3+k) a (threshold (3+k) a d) d := by
  have hs : 0 < 288 * matchingMargin (3+k) a (threshold (3+k) a d) d := by
    rw [show 288 * matchingMargin (3+k) a (threshold (3+k) a d) d =
      (1786368 + 1178304*k + 190656*k^2)*a^2 +
      (5228256 + 3305616*k + 455184*k^2)*(a*d) +
      (1158768 + 488592*k)*d^2 by
        unfold matchingMargin matchingUpper totalMass coreMass threshold
        ring]
    apply binary_positive ha hd hne <;> positivity
  linarith only [hs]

theorem interval_zero_positive (k a d : ℝ)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d) 
    (hne : 0 < a ∨ 0 < d) : 0 < intervalMargin (3+k) a 0 d := by
  have hs : 0 < 288 * intervalMargin (3+k) a 0 d := by
    rw [show 288 * intervalMargin (3+k) a 0 d =
      (108144 + 171936*k + 47376*k^2)*a^2 +
      (3795552 + 3909312*k + 852768*k^2)*(a*d) +
      (14677488 + 15444000*k + 3837456*k^2)*d^2 by
        unfold intervalMargin intervalUpper totalMass coreMass
        ring]
    apply binary_positive ha hd hne <;> positivity
  linarith only [hs]

theorem interval_switch_positive (k a d : ℝ)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d) 
    (hne : 0 < a ∨ 0 < d) : 0 < intervalMargin (3+k) a (threshold (3+k) a d) d := by
  have hs : 0 < 288 * intervalMargin (3+k) a (threshold (3+k) a d) d := by
    rw [show 288 * intervalMargin (3+k) a (threshold (3+k) a d) d =
      (265840 + 290208*k + 69552*k^2)*a^2 +
      (6627680 + 7463520*k + 1787328*k^2)*(a*d) +
      (15886360 + 17039472*k + 4299192*k^2)*d^2 by
        unfold intervalMargin intervalUpper totalMass coreMass threshold
        ring]
    apply binary_positive ha hd hne <;> positivity
  linarith only [hs]

theorem parity_above_switch_positive (k a d v : ℝ)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d) (hv : 0 ≤ v) 
    (hne : 0 < a ∨ 0 < d ∨ 0 < v) : 0 < parityMargin (3+k) a (threshold (3+k) a d + v) d := by
  have hs : 0 < 288 * parityMargin (3+k) a (threshold (3+k) a d + v) d := by
    rw [show 288 * parityMargin (3+k) a (threshold (3+k) a d + v) d =
      (108032 + 290208*k + 54936*k^2)*a^2 +
      (76176*k)*(a*d) +
      (5576000 + 4202448*k + 469800*k^2)*d^2 +
      (1715712 + 643392*k)*(a*v) +
      (10279680 + 4326336*k)*(d*v) +
      (1198080)*v^2 +
      (157808 + 14616*k^2)*(a-d)^2 by
        unfold parityMargin parityUpper totalMass coreMass threshold
        ring]
    apply add_pos_of_pos_of_nonneg
    · apply ternary_positive ha hd hv hne <;> positivity
    · exact mul_nonneg (by positivity) (sq_nonneg (a-d))
  linarith only [hs]

theorem low_margins (k a b d : ℝ) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hne : 0 < a+b+d) (hle : b ≤ threshold (3+k) a d) :
    0 < matchingMargin (3+k) a b d ∧ 0 < intervalMargin (3+k) a b d := by
  have hw : 0 < a ∨ 0 < d := by
    by_cases hA : 0 < a
    · exact Or.inl hA
    by_cases hD : 0 < d
    · exact Or.inr hD
    have za : a = 0 := le_antisymm (le_of_not_gt hA) ha
    have zd : d = 0 := le_antisymm (le_of_not_gt hD) hd
    rw [za, zd] at hle hne
    simp [threshold] at hle hne
    linarith only [hle, hne]
  constructor
  · refine positive_between (f := fun u => matchingMargin (3+k) a u d)
      (q := 2568) hb hle (by norm_num)
      (matching_zero_positive k a d hk ha hd hw)
      (matching_switch_positive k a d hk ha hd hw) ?_
    unfold matchingMargin matchingUpper totalMass coreMass threshold
    ring
  · refine positive_between (f := fun u => intervalMargin (3+k) a u d)
      (q := 5932) hb hle (by norm_num)
      (interval_zero_positive k a d hk ha hd hw)
      (interval_switch_positive k a d hk ha hd hw) ?_
    unfold intervalMargin intervalUpper totalMass coreMass threshold
    ring

theorem high_margin (k a b d : ℝ) (hk : 0 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hne : 0 < a+b+d) (hle : threshold (3+k) a d ≤ b) :
    0 < parityMargin (3+k) a b d := by
  let v := b - threshold (3+k) a d
  have hv : 0 ≤ v := sub_nonneg.mpr hle
  have hw : 0 < a ∨ 0 < d ∨ 0 < v := by
    by_cases hA : 0 < a
    · exact Or.inl hA
    by_cases hD : 0 < d
    · exact Or.inr (Or.inl hD)
    have za : a = 0 := le_antisymm (le_of_not_gt hA) ha
    have zd : d = 0 := le_antisymm (le_of_not_gt hD) hd
    have hB : 0 < b := by linarith only [hne, za, zd]
    exact Or.inr (Or.inr (by simpa [v, threshold, za, zd] using hB))
  have final := parity_above_switch_positive k a d v hk ha hd hv hw
  rwa [show threshold (3+k) a d + v = b by dsimp [v]; ring] at final

theorem three_case_bound (i a b d : ℝ) (hi : 3 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hne : 0 < a+b+d) :
    3364 * chosenUpper i a b d < 65*(totalMass i a b d)^2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ i = 3+k :=
    ⟨i-3, by linarith, by ring⟩
  by_cases high : threshold (3+k) a d ≤ b
  · rw [chosenUpper, if_pos high]
    exact sub_pos.mp (high_margin k a b d hk ha hd hne high)
  · obtain ⟨hm, hc⟩ := low_margins k a b d hk ha hb hd hne (le_of_not_ge high)
    rw [chosenUpper, if_neg high]
    split
    · exact sub_pos.mp hm
    · exact sub_pos.mp hc

theorem normalized_cost_lt_65_div_3364 (i a b d cost : ℝ) (hi : 3 ≤ i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hne : 0 < a+b+d)
    (hcost : cost ≤ chosenUpper i a b d) :
    cost / (totalMass i a b d)^2 < 65/3364 := by
  have h := three_case_bound i a b d hi ha hb hd hne
  apply (div_lt_iff₀ (pow_pos (total_positive i a b d hi ha hb hd hne) 2)).mpr
  linarith only [h, hcost]

theorem total_variation_margin (s u δ : ℝ) (hs : s < 65/3364) (hδ : δ ≤ 57/42050)
    (hu : u ≤ s+δ/2) : u < 1/50 := by linarith

/-- On an unbounded sequence of integer indices, the rule selects matching.
The polynomial identities give the exact numerator and denominator of its cost. -/
theorem limiting_matching_sequence (i : ℝ) (hi : 5 ≤ i) :
    let b := (3*i-14)/12
    0 ≤ b ∧ chosenUpper i 0 b 1 = matchingUpper i 0 b 1 ∧
      3*totalMass i 0 b 1 = 87*i-85 ∧
      72*matchingUpper i 0 b 1 = (39*i-38)*(30*i-35) := by
  dsimp only
  have hlow : ¬threshold i 0 1 ≤ (3*i-14)/12 := by unfold threshold; linarith
  have hbranch : (i-1)*0 ≤ (3*i-5)*1 := by linarith
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · simp only [chosenUpper, if_neg hlow, if_pos hbranch]
  · unfold totalMass coreMass
    ring
  · unfold matchingUpper
    ring

end
end HigherVegaWeightTriangle.Sharp

#print axioms HigherVegaWeightTriangle.Sharp.normalized_cost_lt_65_div_3364
#print axioms HigherVegaWeightTriangle.Sharp.total_variation_margin
#print axioms HigherVegaWeightTriangle.Sharp.limiting_matching_sequence
