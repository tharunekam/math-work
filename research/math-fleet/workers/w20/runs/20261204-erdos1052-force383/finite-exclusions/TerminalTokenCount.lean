import Mathlib

open scoped BigOperators

namespace FleetTerminalTokenCount

/-- An odd prime's total valuation in terminal successors is bounded by its
    valuation in the fixed odd numerator; powers of two contribute nothing. -/
theorem odd_prime_budget (E : Finset ℕ) (k D q : ℕ)
    (hD : D ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2)
    (budget : (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D) :
    (∑ r ∈ E, (r + 1).factorization q) ≤ D.factorization q := by
  have hprod : (∏ r ∈ E, (r + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun r _ => Nat.succ_ne_zero r)
  have hpow : (2 : ℕ) ^ k ≠ 0 := by positivity
  have h := (Nat.factorization_prime_le_iff_dvd hprod (mul_ne_zero hpow hD)).mpr
    budget q hq
  rw [Nat.factorization_prod_apply (fun r _ => Nat.succ_ne_zero r),
    Nat.factorization_mul hpow hD, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply] at h
  simpa [Ne.symm hq2] using h

/-- A terminal using at least one odd token counts against the total token
    multiplicity, including multiplicity of three. Pure powers of two must be
    handled separately and are intentionally excluded by the `uses` hypothesis. -/
theorem card_le_odd_token_budget (E Q : Finset ℕ) (k D : ℕ)
    (hD : D ≠ 0)
    (primes : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (uses : ∀ r ∈ E, ∃ q ∈ Q, q ∣ r + 1)
    (budget : (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D) :
    E.card ≤ ∑ q ∈ Q, D.factorization q := by
  classical
  have one (r : ℕ) (hr : r ∈ E) :
      1 ≤ ∑ q ∈ Q, (r + 1).factorization q := by
    obtain ⟨q, hq, hd⟩ := uses r hr
    have lower := (primes q hq).1.factorization_pos_of_dvd
      (Nat.succ_ne_zero r) hd
    change 0 < (r + 1).factorization q at lower
    have upper : (r + 1).factorization q ≤ ∑ t ∈ Q, (r + 1).factorization t :=
      Finset.single_le_sum (fun t _ => Nat.zero_le _) hq
    exact (Nat.succ_le_of_lt lower).trans upper
  calc
    E.card = ∑ _r ∈ E, 1 := by simp
    _ ≤ ∑ r ∈ E, ∑ q ∈ Q, (r + 1).factorization q := Finset.sum_le_sum one
    _ = ∑ q ∈ Q, ∑ r ∈ E, (r + 1).factorization q := Finset.sum_comm
    _ ≤ ∑ q ∈ Q, D.factorization q := Finset.sum_le_sum (fun q hq =>
      odd_prime_budget E k D q hD (primes q hq).1 (primes q hq).2 budget)

/-- Cancel the seed's factor three and the reserved successor's factor three. -/
theorem cancel_reserved_nine (E : Finset ℕ) (k D : ℕ)
    (budget : 9 * (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * (9 * D)) :
    (∏ r ∈ E, (r + 1)) ∣ 2 ^ k * D := by
  apply Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 9)
  convert budget using 1; ring

end FleetTerminalTokenCount
