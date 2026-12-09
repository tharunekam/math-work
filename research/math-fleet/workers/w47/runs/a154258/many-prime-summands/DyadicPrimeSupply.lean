import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace SunMultiplicity
open Finset

/-- A dyadic interval endpoint has quantitatively many available primes. -/
theorem dyadic_prime_supply (d : ℕ) :
    2 ^ d ≤ (d + 1) * ((range (2 ^ (d + 1) + 1)).filter Nat.Prime).card := by
  have lower : ∀ n : ℕ, 2 ^ n ≤ n.centralBinom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      refine Nat.le_of_mul_le_mul_left (c := n + 1) ?_ (by omega)
      rw [Nat.succ_mul_centralBinom_succ]
      calc
        (n + 1) * (2 ^ n * 2) ≤ (n + 1) * (n.centralBinom * 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
        _ ≤ 2 * (2 * n + 1) * n.centralBinom := by nlinarith
  have upper (n : ℕ) (hn : 0 < n) :
      n.centralBinom ≤ (2 * n) ^ ((range (2 * n + 1)).filter Nat.Prime).card := by
    let f := fun p : ℕ => p ^ n.centralBinom.factorization p
    have eq : (∏ p ∈ (range (2 * n + 1)).filter Nat.Prime, f p) = n.centralBinom := by
      refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom n)
      apply Finset.prod_filter_of_ne
      intro p _ hp
      by_contra h
      exact hp (by simp [f, Nat.factorization_eq_zero_of_not_prime _ h])
    rw [← eq]
    calc
      _ ≤ ∏ _p ∈ (range (2 * n + 1)).filter Nat.Prime, 2 * n := by
        apply Finset.prod_le_prod'
        intro p _
        exact Nat.pow_factorization_choose_le (by omega : 0 < 2 * n)
      _ = _ := by simp
  have h := (lower (2 ^ d)).trans (upper (2 ^ d) (by positivity))
  have twice : 2 * 2 ^ d = (2 : ℕ) ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]
  rw [twice, ← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h

#print axioms dyadic_prime_supply
end SunMultiplicity
