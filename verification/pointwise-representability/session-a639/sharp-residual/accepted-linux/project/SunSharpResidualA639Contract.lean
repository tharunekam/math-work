import lemmas.SunSharpResidualA639

/-!
# Independent contracts for the sharp single-residual threshold
-/

namespace SunSharpResidualA639Contract

private def Good (r : ℕ) : Prop :=
  0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
    ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r

private def BadPrime (p r : ℕ) : Prop :=
  p ∈ r.primeFactors ∧ p % 4 = 3 ∧ ¬ Even (padicValNat p r)

/-- Every obstruction forces an ordered pair of sufficiently large primes. -/
theorem large_pair {r : ℕ} (hr : Good r) (bad : ¬ ∃ x y : ℕ, r = x^2 + y^2) :
    ∃ p q : ℕ, 9283 ≤ p ∧ p < q ∧ 9311 ≤ q ∧
      BadPrime p r ∧ BadPrime q r ∧ p * q ∣ r :=
  SunSharpResidualA639.large_pair hr bad

/-- Every screened positive integer below the stated endpoint is a norm. -/
theorem norm_below {r : ℕ} (hr : Good r) (h : r < 86434013) :
    ∃ x y : ℕ, r = x^2 + y^2 :=
  SunSharpResidualA639.norm_below hr h

/-- The endpoint itself passes the same test and has no representation. -/
theorem sharp : Good 86434013 ∧ ¬ ∃ x y : ℕ, 86434013 = x^2 + y^2 :=
  SunSharpResidualA639.sharp

end SunSharpResidualA639Contract
