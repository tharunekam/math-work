import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace Phantom167772161

/-- The finite identity needed to bound a row of phantom bottoms. -/
theorem geom_prefix (r : ℚ) (n : ℕ) :
    (1-r) * ∑ j ∈ range n, r^j = 1-r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Arbitrary, possibly sparse finite sets of exponents satisfy the same
geometric-series bound. This formulation does not use an infinite series. -/
theorem geom_subset (s : Finset ℕ) {r : ℚ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (1-r) * ∑ j ∈ s, r^j ≤ 1 := by
  let n := s.sup id + 1
  have hsub : s ⊆ range n := by
    intro j hj
    have h : j ≤ s.sup id := Finset.le_sup (f := id) hj
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have hsum : ∑ j ∈ s, r^j ≤ ∑ j ∈ range n, r^j :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hr j)
  calc
    _ ≤ (1-r) * ∑ j ∈ range n, r^j :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hr1.le)
    _ = 1 - r^n := geom_prefix r n
    _ ≤ 1 := sub_le_self _ (pow_nonneg hr n)

/-- Charge finite, distinctly indexed losses to one geometric progression. -/
theorem geometric_charge {ι : Type*} (s : Finset ι) (index : ι → ℕ)
    (inj : Set.InjOn index (↑s : Set ι)) (loss : ι → ℚ) {c r : ℚ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hr1 : r < 1)
    (bound : ∀ x ∈ s, loss x ≤ c * r^(index x)) :
    (1-r) * ∑ x ∈ s, loss x ≤ c := by
  classical
  have hs : ∑ x ∈ s, loss x ≤ c * ∑ j ∈ s.image index, r^j := by
    rw [sum_image inj, mul_sum]
    exact sum_le_sum bound
  calc
    _ ≤ (1-r) * (c * ∑ j ∈ s.image index, r^j) :=
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr1.le)
    _ = c * ((1-r) * ∑ j ∈ s.image index, r^j) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (geom_subset _ hr hr1) hc
    _ = c := mul_one _

end Phantom167772161

#print axioms Phantom167772161.geom_prefix
#print axioms Phantom167772161.geom_subset
#print axioms Phantom167772161.geometric_charge
