import Mathlib

namespace W163.PopularOverlap

/-- A pair of parameters with possibly unequal weights: only their shared
weight can be charged for the radical restriction. -/
theorem weighted_pair (u v a b c : ℕ) (h : c ≤ a+b) :
    min u v * c ≤ u*a+v*b := by
  calc
    _ ≤ min u v * (a+b) := Nat.mul_le_mul_left _ h
    _ = min u v * a + min u v * b := by rw [Nat.mul_add]
    _ ≤ _ := Nat.add_le_add
      (Nat.mul_le_mul_right _ (min_le_left u v))
      (Nat.mul_le_mul_right _ (min_le_right u v))

/-- Denominator-cleared weighted rank-drop bound. The finite permutation
models translation, and the nonnegative drops need not be equal. -/
theorem weighted_sum {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (w d : ι → ℕ) (c : ℕ) (h : ∀ i, c ≤ d i + d (e i)) :
    c * (∑ i, min (w i) (w (e i))) ≤ 2 * (∑ i, w i * d i) := by
  classical
  have hp : (∑ i, w (e i) * d (e i)) = ∑ i, w i * d i :=
    Equiv.sum_comp e (fun i => w i * d i)
  calc
    _ = ∑ i, min (w i) (w (e i)) * c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Nat.mul_comm _ _)
    _ ≤ ∑ i, (w i * d i + w (e i) * d (e i)) :=
      Finset.sum_le_sum (fun i _ => weighted_pair (w i) (w (e i)) (d i) (d (e i)) c (h i))
    _ = _ := by rw [Finset.sum_add_distrib, hp]; omega

/-- The denominator-cleared potential budget is additive over all radical
restrictions, with no dependence on the number of popular directions. -/
theorem weighted_telescoping (step potential : ℕ → ℕ) (eta : ℕ)
    (h : ∀ i, eta * step i + 2 * potential (i+1) ≤ 2 * potential i)
    (n : ℕ) :
    eta * (∑ i ∈ Finset.range n, step i) + 2 * potential n ≤ 2 * potential 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hh := h n
    omega

/-- Algebraic conclusion of the quotient-translate packing inequality. -/
theorem packing_bound (q α η : ℝ) (hq : 0 < q)
    (h : q^2 * α ≤ q + q*(q-1)*η) :
    q*(α-η) ≤ 1-η := by
  by_contra! hc
  have hp := mul_pos hq (sub_pos.mpr hc)
  nlinarith only [h, hp]

#print axioms weighted_pair
#print axioms weighted_sum
#print axioms weighted_telescoping
#print axioms packing_bound

end W163.PopularOverlap
