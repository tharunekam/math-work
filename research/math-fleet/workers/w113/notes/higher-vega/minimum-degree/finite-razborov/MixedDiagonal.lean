import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace W113.MixedDiagonal

variable {I : Type*} [Fintype I]

/-- Any nonnegative symmetric matrix with the indicated row sums has the stated
diagonal quadratic majorant. The vector entries may have arbitrary signs. -/
theorem row_sum_majorant (z d : I → ℝ) (a : I → I → ℝ)
    (hs : ∀ i j, a i j = a j i) (ha : ∀ i j, 0 ≤ a i j)
    (hd : ∀ i, ∑ j, a i j ≤ d i) :
    (∑ i, ∑ j, z i * z j * a i j) ≤ ∑ i, z i ^ 2 * d i := by
  classical
  have pair (i j : I) : 2 * (z i * z j * a i j) ≤
      z i ^ 2 * a i j + z j ^ 2 * a i j := by
    have h := mul_nonneg (sq_nonneg (z i - z j)) (ha i j)
    nlinarith
  have perm : (∑ i, ∑ j, z j ^ 2 * a i j) =
      ∑ i, ∑ j, z i ^ 2 * a i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun t => z i ^ 2 * t) (hs j i)
  have hsum : (∑ i, ∑ j, 2 * (z i * z j * a i j)) ≤
      ∑ i, ∑ j, (z i ^ 2 * a i j + z j ^ 2 * a i j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j
  simp only [Finset.sum_add_distrib] at hsum
  rw [perm] at hsum
  simp_rw [← Finset.mul_sum] at hsum
  have hr : (∑ i, z i ^ 2 * ∑ j, a i j) ≤ ∑ i, z i ^ 2 * d i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _)
  linarith

/-- Overall constant bound for a mixed table allowing positive individual offdiagonal
excesses. An exactly sparse nonnegative array can be supplied as the excess matrix. -/
theorem convex_cap [DecidableEq I] (p d : I → ℝ) (a cost : I → I → ℝ) (C : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hs : ∀ i j, a i j = a j i) (ha : ∀ i j, 0 ≤ a i j)
    (hd : ∀ i, ∑ j, a i j ≤ d i)
    (hc : ∀ i j, cost i j ≤ C + a i j - if j = i then d i else 0) :
    (∑ i, ∑ j, p i * p j * cost i j) ≤ C := by
  classical
  have step (i j : I) :
      p i * p j * cost i j ≤ p i * p j * C + p i * p j * a i j -
        (if j = i then p i ^ 2 * d i else 0) := by
    have h := mul_le_mul_of_nonneg_left (hc i j) (mul_nonneg (hp i) (hp j))
    by_cases e : j = i
    · subst j
      simpa only [if_pos rfl, mul_sub, mul_add, pow_two] using h
    · simpa only [if_neg e, sub_zero, mul_add] using h
  have total : (∑ i, ∑ j, p i * p j * cost i j) ≤ ∑ i, ∑ j,
      (p i * p j * C + p i * p j * a i j -
        if j = i then p i ^ 2 * d i else 0) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => step i j
  have csum : (∑ i, ∑ j, p i * p j * C) = C := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hm, one_mul, ← Finset.sum_mul, hm, one_mul]
  have dsum : (∑ i : I, ∑ j : I, if j = i then p i ^ 2 * d i else 0) =
      ∑ i, p i ^ 2 * d i := by simp
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at total
  rw [csum, dsum] at total
  have hq := row_sum_majorant p d a hs ha hd
  linarith

#print axioms row_sum_majorant
#print axioms convex_cap

end W113.MixedDiagonal
