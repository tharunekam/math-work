import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Weighted collisions in a finite partition

Session `sess-20261210-0111-c022`.  These finite lemmas supply the weighted
fiber Cauchy step for the Erdős 1191 polarized-window argument.  They do not
assert the open asymptotic or registered parent theorem.
-/

open scoped BigOperators

namespace WeightedFiberCauchyC022

/-- Cauchy's inequality for a finite family of natural weights. -/
theorem sum_sq_le_card_mul_sum_sq {α : Type*} (s : Finset α) (w : α → ℕ) :
    (∑ x ∈ s, w x) ^ 2 ≤ s.card * ∑ x ∈ s, w x ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℕ)) w

/-- The weight of pairs in the same fiber, with each distinct pair counted
once using the order on the index type. -/
def collisionWeight {α β : Type*} [LinearOrder α] [DecidableEq β]
    (s : Finset α) (color : α → β) (w : α → ℕ) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s with x < y ∧ color x = color y, w x * w y

/-- The ordered same-fiber double sum consists of its diagonal and two
copies of the unordered collision weight. -/
theorem same_fiber_sum_eq_diagonal_add_twice {α β : Type*}
    [LinearOrder α] [DecidableEq β] (s : Finset α) (color : α → β)
    (w : α → ℕ) :
    (∑ x ∈ s, ∑ y ∈ s with color x = color y, w x * w y) =
      (∑ x ∈ s, w x ^ 2) + 2 * collisionWeight s color w := by
  classical
  have hpoint (x y : α) :
      (if color x = color y then w x * w y else 0) =
        (if x = y then w x ^ 2 else 0) +
        (if x < y ∧ color x = color y then w x * w y else 0) +
        (if y < x ∧ color y = color x then w y * w x else 0) := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp [pow_two]
    · simp [h, ne_of_gt h, not_lt_of_gt h, eq_comm, mul_comm]
  have hswap :
      (∑ x ∈ s, ∑ y ∈ s,
        if y < x ∧ color y = color x then w y * w x else 0) =
      (∑ x ∈ s, ∑ y ∈ s,
        if x < y ∧ color x = color y then w x * w y else 0) := by
    exact Finset.sum_comm
  simp_rw [Finset.sum_filter, hpoint, Finset.sum_add_distrib]
  rw [hswap]
  simp only [Finset.sum_ite_eq]
  simp [collisionWeight, Finset.sum_filter, two_mul, add_assoc]

/-- Summing the squared weights of all fibers gives the diagonal square
weights plus twice the unordered same-fiber collision weight. -/
theorem fiber_square_sum_eq {α β : Type*} [LinearOrder α] [DecidableEq β]
    (s : Finset α) (colors : Finset β) (color : α → β) (w : α → ℕ)
    (hcover : ∀ x ∈ s, color x ∈ colors) :
    (∑ b ∈ colors, (∑ x ∈ s with color x = b, w x) ^ 2) =
      (∑ x ∈ s, w x ^ 2) + 2 * collisionWeight s color w := by
  classical
  calc
    _ = ∑ b ∈ colors, ∑ x ∈ s with color x = b,
        ∑ y ∈ s with color x = color y, w x * w y := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [pow_two, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      ext y
      simp only [Finset.mem_filter]
      rw [(Finset.mem_filter.mp hx).2]
      exact and_congr_right fun _ => eq_comm
    _ = ∑ x ∈ s, ∑ y ∈ s with color x = color y, w x * w y :=
      Finset.sum_fiberwise_of_maps_to hcover _
    _ = _ := same_fiber_sum_eq_diagonal_add_twice s color w

/-- A finite partition into at most `q` colors forces a weighted collision
lower bound, written without subtraction or division in the naturals. -/
theorem weighted_fiber_cauchy {α β : Type*} [LinearOrder α] [DecidableEq β]
    (s : Finset α) (colors : Finset β) (color : α → β) (w : α → ℕ)
    (q : ℕ) (hcover : ∀ x ∈ s, color x ∈ colors) (hcard : colors.card ≤ q) :
    (∑ x ∈ s, w x) ^ 2 ≤
      q * ((∑ x ∈ s, w x ^ 2) + 2 * collisionWeight s color w) := by
  classical
  have hc := sum_sq_le_card_mul_sum_sq colors
    (fun b => ∑ x ∈ s with color x = b, w x)
  rw [Finset.sum_fiberwise_of_maps_to hcover w,
    fiber_square_sum_eq s colors color w hcover] at hc
  exact hc.trans (Nat.mul_le_mul_right _ hcard)

end WeightedFiberCauchyC022

#print axioms WeightedFiberCauchyC022.sum_sq_le_card_mul_sum_sq
#print axioms WeightedFiberCauchyC022.same_fiber_sum_eq_diagonal_add_twice
#print axioms WeightedFiberCauchyC022.fiber_square_sum_eq
#print axioms WeightedFiberCauchyC022.weighted_fiber_cauchy
