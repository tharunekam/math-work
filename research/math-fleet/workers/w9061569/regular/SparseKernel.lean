import Mathlib

namespace Erdos552
open scoped BigOperators

/-- Integer row differences cannot have more absolute mass than squared mass. -/
theorem sparse_int_abs_le_sq (x : ℤ) : |x| ≤ x^2 := by
  by_cases hz : x = 0
  · simp [hz]
  · by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h]
      have h1 : 1 ≤ x := by omega
      nlinarith only [mul_nonneg h (sub_nonneg.mpr h1)]
    · have hn : x ≤ 0 := by omega
      rw [abs_of_nonpos hn]
      have hp : 0 ≤ -x - 1 := by omega
      nlinarith only [mul_nonneg (neg_nonneg.mpr hn) hp]

/-- The row-difference budget summed over the vertices. -/
theorem sparse_row_l1_le_sq {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    (∑ i ∈ s, |a i|) ≤ ∑ i ∈ s, (a i)^2 := by
  exact Finset.sum_le_sum (fun i _ => sparse_int_abs_le_sq (a i))

/-- Transport an exact leave eigen-row through a commuting adjacency and quotient. -/
theorem sparse_quotient_transport {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A L : Matrix ι ι ℤ) (U : Matrix ι κ ℤ) (R : Matrix κ κ ℤ)
    (d z : Matrix Unit ι ℤ) (hcomm : A * L = L * A)
    (hquot : L * U = U * R) (hd : d * L = z) :
    (d * A * U) * R = z * A * U := by
  calc
    _ = d * (A * (U * R)) := by simp only [Matrix.mul_assoc]
    _ = d * (A * (L * U)) := by rw [hquot]
    _ = d * ((L * A) * U) := by rw [← Matrix.mul_assoc A L U, hcomm]
    _ = (d * L) * A * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hd]

/-- A balanced zero-capacity block has reciprocal sum one if nonzero. -/
theorem sparse_zero_capacity (x y : ℤ) (h : x * (y - 1) = 0) (hx : x ≠ 0) :
    y = 1 := by
  rcases mul_eq_zero.mp h with h0 | h0
  · exact (hx h0).elim
  · omega

end Erdos552

#print axioms Erdos552.sparse_int_abs_le_sq
#print axioms Erdos552.sparse_row_l1_le_sq
#print axioms Erdos552.sparse_quotient_transport
#print axioms Erdos552.sparse_zero_capacity
