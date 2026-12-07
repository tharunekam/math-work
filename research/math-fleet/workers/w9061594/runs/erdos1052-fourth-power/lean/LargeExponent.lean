import Graham

namespace E1052Fourth

/-- The forest bound contradicts the cancelled balance once the odd exponent
has reached nine. Smaller exponents are handled by their forced prime divisors. -/
theorem exclude_large {a : ℕ} {T : Finset ℕ} (ha : 9 ≤ a)
    (primes : ∀ p ∈ T, p.Prime)
    (balance : (2^a+1)*(∏ p ∈ T,(p+1)) = 2^(a-4)*3^3*(∏ p ∈ T,p))
    (upper : (∏ p ∈ T, (1+1/(p:ℚ))) ≤ 16384/9765) : False := by
  rw [abundance primes] at upper
  push_cast at upper
  have positiveProduct : (0 : ℚ) < ∏ p ∈ T, (p:ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (primes p hp).pos
  have hbal := congrArg (fun n : ℕ => (n:ℚ)) balance
  push_cast at hbal
  have bound := mul_le_mul_of_nonneg_left ((div_le_iff₀ positiveProduct).mp upper)
    (show 0 ≤ (2:ℚ)^a+1 by positivity)
  rw [hbal,← mul_assoc] at bound
  have numeric := (mul_le_mul_iff_left₀ positiveProduct).mp bound
  have scale : (2:ℚ)^(a-4)*16 = (2:ℚ)^a := by
    rw [show (16:ℚ) = 2^4 by norm_num,← pow_add,show a-4+4 = a by omega]
  have lower : (512:ℚ) ≤ (2:ℚ)^a := by
    calc
      (512:ℚ) = 2^9 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ha
  nlinarith

end E1052Fourth
