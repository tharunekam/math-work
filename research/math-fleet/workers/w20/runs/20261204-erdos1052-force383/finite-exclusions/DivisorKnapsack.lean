import Mathlib

open scoped BigOperators

namespace FleetDivisorKnapsack

/-- A scalar divisor-budget certificate bounds every feasible selected product.

    `cost r` is the odd part of a terminal successor, `weight r` its charge,
    `price d` a certified upper bound for a terminal costing d, and `bound e`
    the certificate value at remaining budget e. Pure powers of two are handled
    separately: each selected terminal here has nontrivial cost. -/
theorem prod_le_of_divisor_certificate (D0 : ℕ)
    (cost : ℕ → ℕ) (weight price bound : ℕ → ℚ)
    (base : ∀ e : ℕ, e ∣ D0 → 1 ≤ bound e)
    (transition : ∀ e : ℕ, e ∣ D0 → ∀ d : ℕ,
      1 < d → d ∣ e → price d * bound (e / d) ≤ bound e) :
    ∀ (S : Finset ℕ) (D : ℕ), D ∣ D0 →
      (∀ r ∈ S, 1 < cost r) →
      (∀ r ∈ S, 0 ≤ weight r) →
      (∀ r ∈ S, weight r ≤ price (cost r)) →
      (∏ r ∈ S, cost r) ∣ D →
      (∏ r ∈ S, weight r) ≤ bound D := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro D hD _ _ _ _
    simpa using base D hD
  | @insert a S ha ih =>
    intro D hD costs nonnegative prices budget
    have ca : 1 < cost a := costs a (Finset.mem_insert_self a S)
    have ca0 : 0 < cost a := by omega
    have wa : 0 ≤ weight a := nonnegative a (Finset.mem_insert_self a S)
    have pa : weight a ≤ price (cost a) := prices a (Finset.mem_insert_self a S)
    have product : cost a * (∏ r ∈ S, cost r) ∣ D := by
      simpa only [Finset.prod_insert ha] using budget
    have divisor : cost a ∣ D :=
      (dvd_mul_right (cost a) (∏ r ∈ S, cost r)).trans product
    have remaining : (∏ r ∈ S, cost r) ∣ D / cost a := by
      apply Nat.dvd_of_mul_dvd_mul_left ca0
      rw [Nat.mul_div_cancel' divisor]
      exact product
    have quotient : D / cost a ∣ D := by
      refine ⟨cost a, ?_⟩
      simpa only [mul_comm] using (Nat.mul_div_cancel' divisor).symm
    have quotient_base : D / cost a ∣ D0 := quotient.trans hD
    have rest := ih (D / cost a) quotient_base
      (fun r hr => costs r (Finset.mem_insert_of_mem hr))
      (fun r hr => nonnegative r (Finset.mem_insert_of_mem hr))
      (fun r hr => prices r (Finset.mem_insert_of_mem hr)) remaining
    have bnonnegative : 0 ≤ bound (D / cost a) :=
      zero_le_one.trans (base (D / cost a) quotient_base)
    rw [Finset.prod_insert ha]
    calc
      weight a * (∏ r ∈ S, weight r) ≤ weight a * bound (D / cost a) :=
        mul_le_mul_of_nonneg_left rest wa
      _ ≤ price (cost a) * bound (D / cost a) :=
        mul_le_mul_of_nonneg_right pa bnonnegative
      _ ≤ bound D := transition D hD (cost a) ca divisor

end FleetDivisorKnapsack
