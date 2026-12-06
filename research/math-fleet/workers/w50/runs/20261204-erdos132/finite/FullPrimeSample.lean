import PrimePowerHeight

namespace Erdos132.FullPrimeSample

open Finset
open Erdos132.PrimePowerHeight (exponent weight)
open scoped BigOperators

/-- If p² < n, the maximal power of p² below n is at least sqrt(n).
The same bound holds for every prime in the sample simultaneously. -/
theorem square_weight {p n : ℕ} (prime : p.Prime) (two : 2 ≤ n) (small : p^2 < n) :
    n ≤ (weight p n)^2 := by
  have base : 1 < p^2 := by nlinarith only [prime.two_le]
  have unit : 1 ≤ exponent p n := by
    apply (Nat.le_log_iff_pow_le base (show n-1 ≠ 0 by omega)).2
    simpa only [pow_one] using (show p^2 ≤ n-1 by omega)
  have step : p^2 ≤ weight p n := by
    simpa only [weight, pow_one] using (Nat.pow_le_pow_right (by omega : 0 < p^2) unit)
  exact (PrimePowerHeight.bounds two prime).2.trans
    (by simpa only [pow_two] using Nat.mul_le_mul_right (weight p n) step)

/-- No bound on the product of the distinct sample primes is needed, only
the individual collision inequalities p² < n. -/
theorem product {α : Type*} (S : Finset α) (label : α → ℤ) (n H : ℕ)
    (two : 2 ≤ n) (height : ∀ d ∈ S, 0 < label d ∧ label d ≤ (H : ℤ))
    (P : Finset ℕ) (primes : ∀ p ∈ P, p.Prime) (small : ∀ p ∈ P, p^2 < n)
    (collision : ∀ p ∈ P, ∀ e : ℕ, (p^e)^2 < n → ∃ d ∈ S, (p : ℤ)^(2*e) ∣ label d) :
    n^P.card ≤ H^(2*S.card) := by
  have budget := PrimePowerHeight.witness_product S label (fun d hd => (height d hd).1)
    P n H primes (fun d hd => (height d hd).2) (by
      intro p hp
      have below : (p^exponent p n)^2 < n :=
        by
          rw [PrimePowerHeight.weight_as_square]
          exact (PrimePowerHeight.bounds two (primes p hp)).1
      obtain ⟨d, hd, divides⟩ := collision p hp (exponent p n) below
      refine ⟨d, hd, ?_⟩
      simpa only [weight, Nat.cast_pow, pow_mul] using divides)
  calc
    n^P.card = ∏ _p ∈ P, n := by simp
    _ ≤ ∏ p ∈ P, (weight p n)^2 :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => square_weight (primes p hp) two (small p hp))
    _ = (∏ p ∈ P, weight p n)^2 := by rw [Finset.prod_pow]
    _ ≤ (H^S.card)^2 := Nat.pow_le_pow_left budget 2
    _ = H^(2*S.card) := by rw [← pow_mul, Nat.mul_comm]

theorem count {n M D R : ℕ} (two : 2 ≤ n) (h : n^M ≤ (n^D)^(2*R)) :
    M ≤ 2*D*R := by
  rw [← pow_mul, show D*(2*R) = 2*D*R by ring] at h
  by_contra! tooMany
  have next := Nat.pow_le_pow_right (by omega : 0 < n) (show 2*D*R+1 ≤ M by omega)
  rw [pow_succ] at next
  have pos : 0 < n^(2*D*R) := pow_pos (by omega) _
  have strict := Nat.mul_lt_mul_of_pos_left (by omega : 1 < n) pos
  rw [Nat.mul_one] at strict
  exact (not_lt_of_ge (next.trans h)) strict

end Erdos132.FullPrimeSample

#print axioms Erdos132.FullPrimeSample.square_weight
#print axioms Erdos132.FullPrimeSample.product
#print axioms Erdos132.FullPrimeSample.count
