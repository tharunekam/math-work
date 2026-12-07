import Mathlib.Tactic

/-! A finite Gram matrix supplies a global upper bound for a quadratic form on the nonnegative orthant. -/

namespace W113.MixedDiagonal

open Finset

theorem nonpositive_of_entrywise_gram {I D : Type*} [Fintype I] [Fintype D]
    (H : I → I → ℝ) (v : I → D → ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (certificate : ∀ i j, H i j + ∑ k, v i k * v j k ≤ 0) :
    ∑ i, ∑ j, x i * x j * H i j ≤ 0 := by
  classical
  have squareSum : (∑ i, ∑ j, x i*x j*(∑ k, v i k*v j k)) =
      ∑ k, (∑ i, x i*v i k)^2 := by
    calc
      _ = ∑ i, ∑ j, ∑ k, (x i*v i k)*(x j*v j k) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i, ∑ k, ∑ j, (x i*v i k)*(x j*v j k) := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, (x i*v i k)*(x j*v j k) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
  have bounded : (∑ i, ∑ j, x i*x j*(H i j + ∑ k, v i k*v j k)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro j _
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hx i) (hx j)) (certificate i j)
  simp only [mul_add, Finset.sum_add_distrib, squareSum] at bounded
  have nonnegative : 0 ≤ ∑ k, (∑ i, x i*v i k)^2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

#print axioms nonpositive_of_entrywise_gram
end W113.MixedDiagonal
