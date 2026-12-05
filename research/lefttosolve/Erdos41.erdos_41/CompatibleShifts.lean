module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

public section

namespace Erdos41.Histogram
open Finset

/-- Three translates with the same mass and energy on a common finite ambient
interval force overlap. For translates by 0,s,s+t of a zero-extended length-J
histogram the ambient cardinality is J+s+t, and the three cross terms are the
ordinary, noncyclic autocorrelations at s, t and s+t. -/
theorem three_translate_overlap {α : Type*} [Fintype α] (x y z : α → ℝ)
    (q E : ℝ) (hx : ∑ i, x i = q) (hy : ∑ i, y i = q) (hz : ∑ i, z i = q)
    (ex : ∑ i, (x i)^2 = E) (ey : ∑ i, (y i)^2 = E) (ez : ∑ i, (z i)^2 = E) :
    9*q^2 ≤ (Fintype.card α : ℝ) *
      (3*E+2*((∑ i, x i*y i)+(∑ i, y i*z i)+(∑ i, x i*z i))) := by
  let f := fun i => x i+y i+z i
  have hsum : ∑ i, f i = 3*q := by
    simp only [f, Finset.sum_add_distrib, hx, hy, hz]
    ring
  have hx' (i : α) : (f i)^2 =
      ((x i)^2+(y i)^2+(z i)^2)+2*(x i*y i+y i*z i+x i*z i) := by
    dsimp [f]
    ring
  have henergy : (∑ i, (f i)^2) =
      3*E+2*((∑ i, x i*y i)+(∑ i, y i*z i)+(∑ i, x i*z i)) := by
    simp_rw [hx']
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ex, ey, ez]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hsum, henergy] at h
  linarith

end Erdos41.Histogram
#print axioms Erdos41.Histogram.three_translate_overlap
