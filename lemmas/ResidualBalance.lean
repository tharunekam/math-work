import Mathlib

set_option warningAsError true

namespace ResidualCardinality

/-- The variable part of the stripped Euler product is strictly increasing. -/
theorem binaryWeight_strictMono (c : ℚ) (hc : 0 < c) :
    StrictMono (fun a : ℕ => c * ((2 : ℚ)^a / ((2 : ℚ)^a + 1))) := by
  intro a b hab
  apply mul_lt_mul_of_pos_left _ hc
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have hpow : (2 : ℚ)^a < (2 : ℚ)^b := pow_lt_pow_right₀ (by norm_num) hab
  linarith only [hpow]

/-- Dividing the registered balance gives the weight, with the natural subtraction justified. -/
theorem weight_of_residual_balance (a k₀ q j : ℕ) (S : Finset ℕ)
    (hk : 1 ≤ k₀) (ha : k₀ ≤ a + 1) (hpos : ∀ p ∈ S, 0 < p)
    (hbal : (2^a + 1) * (∏ p ∈ S, (1 + p)) =
        2^(a+1-k₀) * q^j * ∏ p ∈ S, p) :
    (∏ p ∈ S, (1 + (p : ℚ)) / (p : ℚ)) =
      ((q : ℚ)^j / (2 : ℚ)^(k₀ - 1)) * ((2 : ℚ)^a / ((2 : ℚ)^a + 1)) := by
  have hden : (∏ p ∈ S, (p : ℚ)) ≠ 0 := by
    apply ne_of_gt
    exact Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hr : ((2 : ℚ)^a + 1) * (∏ p ∈ S, (1 + (p : ℚ))) =
      (2 : ℚ)^(a+1-k₀) * (q : ℚ)^j * ∏ p ∈ S, (p : ℚ) := by
    have hh := congrArg (fun n : ℕ => (n : ℚ)) hbal
    push_cast at hh
    exact hh
  have hexp : (a+1-k₀) + (k₀-1) = a := by omega
  have hpow : (2 : ℚ)^(a+1-k₀) * 2^(k₀-1) = 2^a := by rw [← pow_add, hexp]
  rw [Finset.prod_div_distrib]
  field_simp
  linear_combination (2 : ℚ)^(k₀-1) * hr + ((q : ℚ)^j * ∏ p ∈ S, (p : ℚ)) * hpow

end ResidualCardinality

#print axioms ResidualCardinality.binaryWeight_strictMono
#print axioms ResidualCardinality.weight_of_residual_balance
