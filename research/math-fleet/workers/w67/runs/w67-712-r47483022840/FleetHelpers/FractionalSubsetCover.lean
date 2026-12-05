import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FleetHelpers.FractionalSubsetCover

open Finset

/-- A nonnegative weighted collection of incidence inequalities bounds the
total of all variables when every coordinate receives weight at least D. -/
theorem covers {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (support : κ → Finset ι) (bound weight : κ → ℕ) (x : ι → ℕ) (D : ℕ)
    (valid : ∀ j, ∑ i ∈ support j, x i ≤ bound j)
    (covered : ∀ i, D ≤ ∑ j, if i ∈ support j then weight j else 0) :
    D * ∑ i, x i ≤ ∑ j, weight j * bound j := by
  classical
  have col (j : κ) :
      (∑ i, (if i ∈ support j then weight j else 0) * x i) =
      weight j * ∑ i ∈ support j, x i := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i ∈ univ.filter (fun i => i ∈ support j), weight j * x i := by
        rw [Finset.sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : i ∈ support j <;> simp [h]
      _ = _ := by simp
  calc
    D * ∑ i, x i = ∑ i, D * x i := Finset.mul_sum _ _ _
    _ ≤ ∑ i, (∑ j, if i ∈ support j then weight j else 0) * x i := by
      exact sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (covered i))
    _ = ∑ j, ∑ i, (if i ∈ support j then weight j else 0) * x i := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ j, weight j * ∑ i ∈ support j, x i := sum_congr rfl (fun j _ => col j)
    _ ≤ ∑ j, weight j * bound j :=
      sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (valid j))

theorem excludes {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (support : κ → Finset ι) (bound weight : κ → ℕ) (x : ι → ℕ) (D goal : ℕ)
    (valid : ∀ j, ∑ i ∈ support j, x i ≤ bound j)
    (covered : ∀ i, D ≤ ∑ j, if i ∈ support j then weight j else 0)
    (budget : (∑ j, weight j * bound j) < D * goal) : (∑ i, x i) < goal := by
  apply Nat.lt_of_not_ge
  intro h
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left D h).trans
    (covers support bound weight x D valid covered))) budget

end FleetHelpers.FractionalSubsetCover
