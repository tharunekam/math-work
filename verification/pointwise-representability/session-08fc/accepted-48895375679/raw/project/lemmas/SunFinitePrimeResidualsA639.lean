import lemmas.SunPrimeTableTransportA639
import lemmas.SunPrimeOrderApplication062e
import lemmas.SunColumnResidualsA639

/-!
# Single-period finite-prime residuals for the Sun sieve

Original sieve: sess-20261208-1450-91c7b2. Numeric interface and proposed
adapter: sess-20261210-010820-87e9. Prime semantics: sess-20261210-0106-062e.
One-period assembly: sess-20261210-0037-a639.

The hypothesis below is exactly the output of the numeric restoration,
quantified over forbidden assignments. It is not a proof of restoration.
The conclusion does not control primes beyond 9239.
-/

namespace SunFinitePrimeResidualsA639

open SunPeelingCertificateA639 (period survivorLowerBound rows)

/-- The exact numeric restoration target, in its original conjunct order. -/
def Restored : Prop :=
  ∀ f : Nat → Nat, ∃ values : List Nat, survivorLowerBound ≤ values.length ∧
    values.Nodup ∧ ∀ b ∈ values, b < period ∧
      ∀ row ∈ rows, b % row.2 ≠ f row.1 % row.2

/-- Transport without changing the list, its order, or the forbidden family. -/
theorem counted (restore : Restored) :
    SunPrimeOrderApplication062e.Counted period survivorLowerBound := by
  intro f
  obtain ⟨xs, lower, distinct, okay⟩ := restore f
  have avoids := (SunPrimeTableTransportA639.avoids_rows_iff xs (fun b => b) f).mp
    (fun b hb => (okay b hb).2)
  exact ⟨xs, distinct, lower, fun b hb => ⟨(okay b hb).1, avoids b hb⟩⟩

-- Compare the core and Mathlib arithmetic interfaces while the exponent is
-- symbolic. No power of nine at the full certified period is evaluated.
private theorem at_period {M R n : Nat}
    (count : SunPrimeOrderApplication062e.Counted M R) (hM : 11 ≤ M)
    (h4 : n % 4 ≠ 0) (hsize : 8 * 9 ^ (M + 1) < n) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : List Nat, rs.Nodup ∧
      (if n % 3 = 1 then 2 else 9) * R ≤ rs.length ∧
      ∀ r ∈ rs, 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
        (∀ p : Nat, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
        ∃ b d : Nat, b < M ∧ d < 9 ∧
          n = r + 4 ^ a * 9 ^ (b + 2) + 4 ^ c * 25 ^ d := by
  refine SunColumnResidualsA639.parity_residuals
    (n := n) (M := M) (R := R)
    (fun r => ∀ p : Nat, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r)
    hM h4 hsize ?_
  intro α β d hα _ _ hfit
  exact SunPrimeOrderApplication062e.counted_positive_residuals
    (α := α) (β := β) (d := d) (n := n) count hα hfit

/-- One parity shape works simultaneously for the whole distinct list.
The length factor is two for n = 1 mod 3 and nine otherwise. -/
theorem finite_prime_residuals (restore : Restored) {n : Nat}
    (h4 : n % 4 ≠ 0) (hsize : 8 * 9 ^ (period + 1) < n) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : List Nat, rs.Nodup ∧
      (if n % 3 = 1 then 2 else 9) * survivorLowerBound ≤ rs.length ∧
      ∀ r ∈ rs, 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
        (∀ p : Nat, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
        ∃ b d : Nat, b < period ∧ d < 9 ∧
          n = r + 4 ^ a * 9 ^ (b + 2) + 4 ^ c * 25 ^ d :=
  at_period (M := period) (R := survivorLowerBound) (n := n)
    (counted restore) (by decide) h4 hsize

end SunFinitePrimeResidualsA639
