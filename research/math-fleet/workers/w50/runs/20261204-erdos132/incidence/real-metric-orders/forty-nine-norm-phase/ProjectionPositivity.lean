import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators
namespace Erdos132.F49Projection

/-- Sum-of-squares lower bound for a family of finite measurements with fixed row sum. -/
theorem centered_nonneg {α β : Type*} (S : Finset α) (I : Finset β)
    (f : β → α → ℤ) (p q : ℤ) (h : ∀ x ∈ S, ∑ t ∈ I, f t x = q) :
    0 ≤ (∑ x ∈ S, ∑ y ∈ S, ∑ t ∈ I, f t x * f t y) -
      2 * p * q * (S.card : ℤ) + (I.card : ℤ) * p ^ 2 := by
  classical
  have cross : (∑ t ∈ I, (∑ x ∈ S, f t x)^2) =
      ∑ x ∈ S, ∑ y ∈ S, ∑ t ∈ I, f t x * f t y := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    calc
      _ = ∑ x ∈ S, ∑ t ∈ I, ∑ y ∈ S, f t x * f t y := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have first : (∑ t ∈ I, ∑ x ∈ S, f t x) = (S.card : ℤ) * q := by
    rw [Finset.sum_comm]
    calc
      (∑ x ∈ S, ∑ t ∈ I, f t x) = ∑ _x ∈ S, q :=
        Finset.sum_congr rfl h
      _ = (S.card : ℤ) * q := by simp
  have nonneg : 0 ≤ ∑ t ∈ I, ((∑ x ∈ S, f t x) - p)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have expand : (∑ t ∈ I, ((∑ x ∈ S, f t x) - p)^2) =
      (∑ t ∈ I, (∑ x ∈ S, f t x)^2) -
      (2 * p) * (∑ t ∈ I, ∑ x ∈ S, f t x) + (I.card : ℤ)*p^2 := by
    rw [Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib]
    calc
      _ = ∑ t ∈ I, (((∑ x ∈ S, f t x)^2 -
          (2*p)*(∑ x ∈ S, f t x)) + p^2) := by
            apply Finset.sum_congr rfl
            intro t ht
            ring
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [expand, cross, first] at nonneg
  nlinarith only [nonneg]

/-- Summing a function of an edge label uses its ordered multiplicity in the full Cartesian square. -/
theorem by_label {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset α) (label : α → α → κ) (w : κ → ℤ) :
    (∑ h, w h * (∑ x ∈ S, ∑ y ∈ S, if label x y = h then (1:ℤ) else 0)) =
    ∑ x ∈ S, ∑ y ∈ S, w (label x y) := by
  classical
  simp only [Finset.mul_sum]
  calc
    _ = ∑ x ∈ S, ∑ h : κ, ∑ y ∈ S, w h *
        (if label x y = h then (1:ℤ) else 0) := Finset.sum_comm
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ h : κ, w h *
        (if label x y = h then (1:ℤ) else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp [mul_ite]

#print axioms centered_nonneg
#print axioms by_label
end Erdos132.F49Projection
