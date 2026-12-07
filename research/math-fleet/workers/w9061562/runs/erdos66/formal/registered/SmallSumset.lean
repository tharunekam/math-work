import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos66.SmallSumset

open Finset
open scoped Classical

/-- An upper bound on ordered representations in B and a finite cover of T+T
bound the number of ordered pairs in T². The set B itself may be infinite. -/
theorem card_sq_le_of_fiber_cap (B : Set ℕ) (T S : Finset ℕ) (K : ℕ)
    (sub : ∀ x ∈ T, x ∈ B)
    (cover : ∀ x ∈ T, ∀ y ∈ T, x+y ∈ S)
    (cap : ∀ n ∈ S, ((antidiagonal n).filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card ≤ K) :
    T.card ^ 2 ≤ K * S.card := by
  classical
  have maps (p : ℕ × ℕ) (hp : p ∈ T.product T) : p.1+p.2 ∈ S := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact cover _ hx _ hy
  calc
    T.card ^ 2 = (T.product T).card := by
      rw [pow_two]
      exact (card_product T T).symm
    _ = ∑ n ∈ S, ((T.product T).filter (fun p => p.1+p.2=n)).card :=
      card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1+p.2) maps
    _ ≤ ∑ n ∈ S, K := by
      apply sum_le_sum
      intro n hn
      refine Nat.le_trans (card_le_card ?_) (cap n hn)
      intro p hp
      obtain ⟨hprod,hsum⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp hprod
      exact mem_filter.mpr ⟨mem_antidiagonal.mpr hsum, sub _ hx, sub _ hy⟩
    _ = K * S.card := by simp [Nat.mul_comm]

/-- The numerical form for a cover of cardinality at most M. -/
theorem card_sq_le_mul (B : Set ℕ) (T S : Finset ℕ) (K M : ℕ)
    (sub : ∀ x ∈ T, x ∈ B)
    (cover : ∀ x ∈ T, ∀ y ∈ T, x+y ∈ S)
    (cap : ∀ n ∈ S, ((antidiagonal n).filter (fun p => p.1 ∈ B ∧ p.2 ∈ B)).card ≤ K)
    (size : S.card ≤ M) : T.card ^ 2 ≤ K*M :=
  (card_sq_le_of_fiber_cap B T S K sub cover cap).trans (Nat.mul_le_mul_left K size)

end Erdos66.SmallSumset

#print axioms Erdos66.SmallSumset.card_sq_le_of_fiber_cap
#print axioms Erdos66.SmallSumset.card_sq_le_mul
