module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Scalar upper bounds on the higher Vega weight triangle

The index is allowed to be real and at least three. The graph argument supplies
a physical half whose unnormalized cost is bounded by the appropriate branch.
The complete degree-two coefficient identities below are over the reals.
-/

@[expose] public section

namespace HigherVegaWeightTriangle

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def coreMass (i a d : ℝ) := (3*i-1)*a + (9*i-7)*d

def totalMass (i a b d : ℝ) := coreMass i a d + 8*b + (18*i-12)*d

def threshold (i a d : ℝ) := (3*i-1)*a/6 + (3*i-2)*d/12

def matchingUpper (i a b d : ℝ) :=
  (b+(3*i-2)*d) * (((i-1)*a+4*b+(9*i-7)*d)/2)

def intervalUpper (i a b d : ℝ) :=
  let x := b+d
  let l := b+(3*i-3)*d
  let c := a+3*d
  let r := ((i-1)*a+(9*i-7)*d)/2
  x^2 + 2*l*x + r^2/2 + (c/2-2*d)*r + c^2/8

def parityUpper (i a b d : ℝ) :=
  let c := a+3*d
  let h := b+(3*i-2)*d
  c^2*i^2/8 - (i-1)*c*d + h*coreMass i a d/2

def matchingMargin (i a b d : ℝ) :=
  (totalMass i a b d)^2 - 51*matchingUpper i a b d

def intervalMargin (i a b d : ℝ) :=
  (totalMass i a b d)^2 - 51*intervalUpper i a b d

def parityMargin (i a b d : ℝ) :=
  (totalMass i a b d)^2 - 51*parityUpper i a b d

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
    (hne : 0 < a ∨ 0 < d) :
    0 < matchingMargin (3+k) a 0 d := by
  have hs : 0 < 288 * matchingMargin (3+k) a 0 d := by
    rw [show 288 * matchingMargin (3+k) a 0 d =
      (18432 + 13824*k + 2592*k^2)*a^2 +
      (182880 + 136080*k + 24624*k^2)*(a*d) +
      (78912 + 60912*k + 11664*k^2)*d^2 by
        unfold matchingMargin matchingUpper totalMass coreMass
        ring]
    apply binary_positive ha hd hne <;> positivity
  linarith only [hs]

theorem matching_switch_positive (k a d : ℝ)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hne : 0 < a ∨ 0 < d) :
    0 < matchingMargin (3+k) a (threshold (3+k) a d) d := by
  have hs : 0 < 288 * matchingMargin (3+k) a (threshold (3+k) a d) d := by
    rw [show 288 * matchingMargin (3+k) a (threshold (3+k) a d) d =
      (28544 + 18960*k + 3096*k^2)*a^2 +
      (89704 + 58572*k + 8604*k^2)*(a*d) +
      (36212 + 23628*k + 3528*k^2)*d^2 by
        unfold matchingMargin matchingUpper totalMass coreMass threshold
        ring]
    apply binary_positive ha hd hne <;> positivity
  linarith only [hs]

theorem interval_zero_positive (k a d : ℝ)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hne : 0 < a ∨ 0 < d) :
    0 < intervalMargin (3+k) a 0 d := by
  have hs : 0 < 288 * intervalMargin (3+k) a 0 d := by
    rw [show 288 * intervalMargin (3+k) a 0 d =
      (1908 + 2808*k + 756*k^2)*a^2 +
      (61704 + 62640*k + 13608*k^2)*(a*d) +
      (238644 + 248184*k + 61236*k^2)*d^2 by
        unfold intervalMargin intervalUpper totalMass coreMass
        ring]
    apply binary_positive ha hd hne <;> positivity
  linarith only [hs]

theorem interval_switch_positive (k a d : ℝ)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hne : 0 < a ∨ 0 < d) :
    0 < intervalMargin (3+k) a (threshold (3+k) a d) d := by
  have hs : 0 < 288 * intervalMargin (3+k) a (threshold (3+k) a d) d := by
    rw [show 288 * intervalMargin (3+k) a (threshold (3+k) a d) d =
      (5492 + 5496*k + 1260*k^2)*a^2 +
      (110920 + 121608*k + 28800*k^2)*(a*d) +
      (259490 + 274548*k + 68706*k^2)*d^2 by
        unfold intervalMargin intervalUpper totalMass coreMass threshold
        ring]
    apply binary_positive ha hd hne <;> positivity
  linarith only [hs]

theorem parity_above_switch_positive (k a d v : ℝ)
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hne : 0 < a ∨ 0 < d ∨ 0 < v) :
    0 < parityMargin (3+k) a (threshold (3+k) a d + v) d := by
  have hs : 0 < 288 * parityMargin (3+k) a (threshold (3+k) a d + v) d := by
    rw [show 288 * parityMargin (3+k) a (threshold (3+k) a d + v) d =
      (5492 + 5496*k + 1260*k^2)*a^2 +
      (5656 + 9612*k + 1260*k^2)*(a*d) +
      (105572 + 79932*k + 10872*k^2)*d^2 +
      (27264 + 10224*k)*(a*v) +
      (160320 + 67536*k)*(d*v) +
      (18432)*v^2 by
        unfold parityMargin parityUpper totalMass coreMass threshold
        ring]
    apply ternary_positive ha hd hv hne <;> positivity
  linarith only [hs]

/-- A quadratic with nonpositive quadratic coefficient stays positive between
two strictly positive endpoints. The identity avoids dividing by the endpoint. -/
theorem positive_between {f : ℝ → ℝ} {t b q : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t)
    (hq : 0 ≤ q) (h0 : 0 < f 0) (ht : 0 < f t)
    (identity : t * f b = (t-b)*f 0 + b*f t + q*t*b*(t-b)) : 0 < f b := by
  rcases eq_or_lt_of_le hb with h | h
  · simpa [← h] using h0
  · have ht0 : 0 ≤ t := le_trans hb hbt
    have left := mul_nonneg (sub_nonneg.mpr hbt) h0.le
    have right := mul_pos h ht
    have correction := mul_nonneg (mul_nonneg (mul_nonneg hq ht0) hb) (sub_nonneg.mpr hbt)
    have hp : 0 < t * f b := by
      rw [identity]
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos left right) correction
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_not_gt hn))) hp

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
      (q := 38) hb hle (by norm_num)
      (matching_zero_positive k a d hk ha hd hw)
      (matching_switch_positive k a d hk ha hd hw) ?_
    unfold matchingMargin matchingUpper totalMass coreMass threshold
    ring
  · refine positive_between (f := fun u => intervalMargin (3+k) a u d)
      (q := 89) hb hle (by norm_num)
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

def chosenUpper (i a b d : ℝ) :=
  if threshold i a d ≤ b then parityUpper i a b d
  else if (i-1)*a ≤ (3*i-5)*d then matchingUpper i a b d
  else intervalUpper i a b d

theorem three_case_bound (i a b d : ℝ) (hi : 3 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hne : 0 < a+b+d) :
    51 * chosenUpper i a b d < (totalMass i a b d)^2 := by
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

theorem total_positive (i a b d : ℝ) (hi : 3 ≤ i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hne : 0 < a+b+d) : 0 < totalMass i a b d := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ i = 3+k :=
    ⟨i-3, by linarith, by ring⟩
  have e : totalMass (3+k) a b d = 8*(a+b+d) + 3*(k*a) + 54*d + 27*(k*d) := by
    unfold totalMass coreMass
    ring
  rw [e]
  have hka := mul_nonneg hk ha
  have hkd := mul_nonneg hk hd
  linarith only [hne, hka, hkd, hd]

/-- Every graph witness bounded by the selected polynomial has normalized
unordered cost strictly below 1/51. -/
theorem normalized_cost_lt_one_div_51 (i a b d cost : ℝ) (hi : 3 ≤ i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hne : 0 < a+b+d)
    (hcost : cost ≤ chosenUpper i a b d) :
    cost / (totalMass i a b d)^2 < 1/51 := by
  have h := three_case_bound i a b d hi ha hb hd hne
  apply (div_lt_iff₀ (pow_pos (total_positive i a b d hi ha hb hd hne) 2)).mpr
  linarith only [h, hcost]

/-- The two remaining matching vertices accommodate the required mass. -/
theorem matching_capacity (i a b d : ℝ) (hcase : (i-1)*a ≤ (3*i-5)*d) :
    ((i-1)*a+4*b+(9*i-7)*d)/2 ≤ 2*(b+(3*i-3)*d) := by
  linarith only [hcase]

/-- The interval prefix fits in the second core block on its branch. -/
theorem interval_capacity (i a d : ℝ) (hi : 3 ≤ i) (hd : 0 ≤ d)
    (hcase : (3*i-5)*d ≤ (i-1)*a) :
    ((i-1)*a+(9*i-7)*d)/2 ≤ i*a+(3*i-2)*d := by
  have hip : 0 < i-1 := by linarith
  have hscale : 0 ≤ (i+1)*((i-1)*a-(3*i-5)*d) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hcase)
  have hextra : 0 ≤ 4*(i-2)*d := mul_nonneg (by linarith) hd
  have hproduct : 0 ≤ (i-1)*((i+1)*a-(3*i-3)*d) := by
    calc
      0 ≤ (i+1)*((i-1)*a-(3*i-5)*d) + 4*(i-2)*d := add_nonneg hscale hextra
      _ = (i-1)*((i+1)*a-(3*i-3)*d) := by ring
  by_contra h
  have hneg : (i+1)*a-(3*i-3)*d < 0 := by linarith only [lt_of_not_ge h]
  exact (not_lt_of_ge hproduct) (mul_neg_of_pos_of_neg hip hneg)

/-- The continuous last-bin remainder in the interval policy is between zero
and one eighth of the squared bin width. -/
theorem bin_remainder (c θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    0 ≤ c^2*θ*(1-θ)/2 ∧ c^2*θ*(1-θ)/2 ≤ c^2/8 := by
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) hθ) (sub_nonneg.mpr hθ')) (by norm_num)
  · have hsq := div_nonneg (mul_nonneg (sq_nonneg c) (sq_nonneg (2*θ-1)))
        (by norm_num : (0 : ℝ) ≤ 8)
    calc
      c^2*θ*(1-θ)/2 ≤ c^2*θ*(1-θ)/2 + c^2*(2*θ-1)^2/8 :=
        le_add_of_nonneg_right hsq
      _ = c^2/8 := by ring

theorem total_variation_margin (s u δ : ℝ) (hs : s < 1/51) (hδ : δ ≤ 1/1275)
    (hu : u ≤ s+δ/2) : u < 1/50 := by linarith

end
end HigherVegaWeightTriangle

#print axioms HigherVegaWeightTriangle.positive_between
#print axioms HigherVegaWeightTriangle.three_case_bound
#print axioms HigherVegaWeightTriangle.normalized_cost_lt_one_div_51
#print axioms HigherVegaWeightTriangle.total_variation_margin
#print axioms HigherVegaWeightTriangle.matching_capacity
#print axioms HigherVegaWeightTriangle.interval_capacity
#print axioms HigherVegaWeightTriangle.bin_remainder
