import lemmas.SunFullPeriodA639

/-!
# Independent original-table count and finite-sieve contracts

The second result requires the explicit size bound. The prime cutoff is 9239.
-/

namespace SunFullPeriodA639Contract

open SunPeelingCertificateA639 (period survivorLowerBound rows)

/-- The uniform count holds for every forbidden assignment. -/
theorem restored (f : Nat → Nat) :
    ∃ xs : List Nat, survivorLowerBound ≤ xs.length ∧ xs.Nodup ∧
      ∀ b ∈ xs, b < period ∧ ∀ u ∈ rows,
        b % u.2 ≠ f u.1 % u.2 :=
  SunFullPeriodA639.restored f

/-- The original two square coordinates have the claimed distinct residuals. -/
theorem finite_sieve {n : Nat}
    (h4 : ¬ 4 ∣ n) (hsize : 8 * 9 ^ (period + 1) < n) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : List Nat, rs.Nodup ∧
      (if n % 3 = 1 then 2 else 9) * survivorLowerBound ≤ rs.length ∧
      ∀ r ∈ rs, 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
        (∀ p : Nat, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
        ∃ b d : Nat, b < period ∧ d < 9 ∧
          n = (2 ^ a * 3 ^ (b + 2)) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + r :=
  SunFullPeriodA639.finite_sieve h4 hsize

end SunFullPeriodA639Contract
