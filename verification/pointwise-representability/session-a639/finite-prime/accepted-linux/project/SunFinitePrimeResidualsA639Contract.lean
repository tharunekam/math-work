import lemmas.SunFinitePrimeResidualsA639

/-!
# Fixed consumer contracts for the quantified numerical restoration output

The restoration premise is explicit in both declarations. The prime cutoff
and all lower bounds refer to the original tables and their certified constants.
-/

namespace SunFinitePrimeResidualsA639Contract

open SunPeelingCertificateA639 (period survivorLowerBound rows)

/-- Same witnesses suffice for the original prime-order counting interface. -/
theorem counted
    (h : ∀ f : Nat → Nat, ∃ xs : List Nat, survivorLowerBound ≤ xs.length ∧
      xs.Nodup ∧ ∀ b ∈ xs, b < period ∧
        ∀ u ∈ rows, b % u.2 ≠ f u.1 % u.2) :
    ∀ f : Nat → Nat, ∃ xs : List Nat, xs.Nodup ∧ survivorLowerBound ≤ xs.length ∧
      ∀ b ∈ xs, b < period ∧
        ∀ u ∈ SunPrimeOrderData062e.rows, b % u.2 ≠ f u.1 % u.2 :=
  SunFinitePrimeResidualsA639.counted h

/-- The single-period endpoint with both lower bounds and all offset data. -/
theorem finite_prime_residuals
    (h : ∀ f : Nat → Nat, ∃ xs : List Nat, survivorLowerBound ≤ xs.length ∧
      xs.Nodup ∧ ∀ b ∈ xs, b < period ∧
        ∀ u ∈ rows, b % u.2 ≠ f u.1 % u.2)
    {n : Nat} (h4 : n % 4 ≠ 0) (hsize : 8 * 9 ^ (period + 1) < n) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : List Nat,
      rs.Nodup ∧ (if n % 3 = 1 then 2 else 9) * survivorLowerBound ≤ rs.length ∧
      ∀ r ∈ rs, 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
        (∀ p : Nat, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
        ∃ b d : Nat, b < period ∧ d < 9 ∧
          n = r + 4 ^ a * 9 ^ (b + 2) + 4 ^ c * 25 ^ d :=
  SunFinitePrimeResidualsA639.finite_prime_residuals h h4 hsize

end SunFinitePrimeResidualsA639Contract
