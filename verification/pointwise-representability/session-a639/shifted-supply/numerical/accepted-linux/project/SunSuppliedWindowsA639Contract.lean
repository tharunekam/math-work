import lemmas.SunSuppliedWindowsA639

/-!
# Independent statements for the full numerical windows
-/

namespace SunSuppliedWindowsA639Contract

open SunPeelingCertificateA639 (period survivorLowerBound)

private def Entry (n t J a c r : ℕ) : Prop :=
  0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
    (∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
    ∃ b d : ℕ, t + 1 ≤ b ∧ b ≤ (period + 1) * t ∧ d < 9 * J ∧
      n = r + 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d

private def OddInert (p r : ℕ) : Prop :=
  p ∈ r.primeFactors ∧ p % 4 = 3 ∧ ¬ Even (padicValNat p r)

/-- Original numerical count transferred to the semantic table. -/
theorem counted (f : ℕ → ℕ) :
    ∃ xs : List ℕ, xs.Nodup ∧ survivorLowerBound ≤ xs.length ∧
      ∀ x ∈ xs, x < period ∧ ∀ u ∈ SunPrimeOrderData062e.rows,
        x % u.2 ≠ f u.1 % u.2 :=
  SunSuppliedWindowsA639.counted f

/-- The threefold count with all numerical inputs discharged. -/
theorem triple {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hs : 8 * 9 ^ ((period + 1) * t) < n) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = t * ((3 * t) * ((if n % 3 = 1 then 2 else 9) * survivorLowerBound)) ∧
      ∀ r ∈ rs, Entry n t (3 * t) a c r :=
  SunSuppliedWindowsA639.triple ht h4 hs

/-- The exact numerical count after trimming. -/
theorem wide {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hs : 8 * 9 ^ ((period + 1) * t) < n) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = (16 * (((period + 1) * t) / 211)) *
        ((if n % 3 = 1 then 2 else 9) * (t * survivorLowerBound - (676 - t))) ∧
      ∀ r ∈ rs, Entry n t (16 * (((period + 1) * t) / 211)) a c r :=
  SunSuppliedWindowsA639.wide ht h4 hs

/-- Distinct screened residuals for any failure of the original representation. -/
theorem many_obstructions {n t : ℕ} (ht : 1 ≤ t) (h4 : ¬ 4 ∣ n)
    (hs : 8 * 9 ^ ((period + 1) * t) < n)
    (bad : ¬ ∃ a b c d x y : ℕ,
      n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + y ^ 2) :
    ∃ a c : ℕ, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset ℕ,
      rs.card = (16 * (((period + 1) * t) / 211)) *
        ((if n % 3 = 1 then 2 else 9) * (t * survivorLowerBound - (676 - t))) ∧
      ∀ r ∈ rs, Entry n t (16 * (((period + 1) * t) / 211)) a c r ∧
        86434013 ≤ r ∧ ∃ p q : ℕ, 9283 ≤ p ∧ p < q ∧ 9311 ≤ q ∧
          OddInert p r ∧ OddInert q r ∧ p * q ∣ r :=
  SunSuppliedWindowsA639.many_obstructions ht h4 hs bad

end SunSuppliedWindowsA639Contract
