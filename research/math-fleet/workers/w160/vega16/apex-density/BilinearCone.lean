import Mathlib

namespace W160BilinearCone

open scoped BigOperators

/-- A coefficientwise lower bound by a finite sum of rank-one forms
certifies nonnegativity whenever each weighted product is nonnegative. -/
theorem nonneg_of_products {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]
    (K : I → J → ℝ) (L : T → I → ℝ) (R : T → J → ℝ) (a : T → ℝ)
    (x : I → ℝ) (y : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (entries : ∀ i j, (∑ t, a t * L t i * R t j) ≤ K i j)
    (products : ∀ t, 0 ≤ a t * (∑ i, L t i * x i) * (∑ j, R t j * y j)) :
    0 ≤ ∑ i, ∑ j, K i j * x i * y j := by
  classical
  have expansion :
      (∑ t, a t * (∑ i, L t i * x i) * (∑ j, R t j * y j)) =
      ∑ i, ∑ j, (∑ t, a t * L t i * R t j) * x i * y j := by
    calc
      _ = ∑ t, ∑ i, ∑ j, (a t * L t i * R t j) * x i * y j := by
        apply Finset.sum_congr rfl
        intro t _
        calc
          a t * (∑ i, L t i * x i) * (∑ j, R t j * y j) =
              (∑ i, a t * (L t i * x i)) * (∑ j, R t j * y j) := by
                rw [← Finset.mul_sum]
          _ = ∑ i, (a t * (L t i * x i)) * (∑ j, R t j * y j) := by
                rw [Finset.sum_mul]
          _ = _ := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                ring
      _ = ∑ i, ∑ t, ∑ j, (a t * L t i * R t j) * x i * y j := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ t, (a t * L t i * R t j) * x i * y j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.sum_mul]
  calc
    0 ≤ ∑ t, a t * (∑ i, L t i * x i) * (∑ j, R t j * y j) :=
      Finset.sum_nonneg fun t _ => products t
    _ = _ := expansion
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (entries i j) (hx i)) (hy j)

end W160BilinearCone

#print axioms W160BilinearCone.nonneg_of_products
