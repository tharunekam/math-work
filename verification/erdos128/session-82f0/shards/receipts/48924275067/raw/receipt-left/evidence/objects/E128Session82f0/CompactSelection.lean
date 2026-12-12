import Mathlib

/-!
Finite weighted selection for exact sparse-half certificates.
Session sess-20261211-2255-82f0. Every retained half has positive weight.
-/

open scoped BigOperators

namespace E128Session82f0.CompactSelection

theorem exists_le_of_positive_weighted_sum
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (weight value : ι → ℝ) (bound : ℝ)
    (hweight : ∀ i, 0 < weight i)
    (hsum : (∑ i, weight i * value i) ≤ bound * (∑ i, weight i)) :
    ∃ i, value i ≤ bound := by
  classical
  by_contra hnone
  have hvalue : ∀ i, bound < value i := by
    intro i
    exact lt_of_not_ge (fun h => hnone ⟨i, h⟩)
  let i : ι := Classical.choice inferInstance
  have hstrict : (∑ j, weight j * bound) < ∑ j, weight j * value j :=
    Finset.sum_lt_sum
      (fun j _ => (mul_lt_mul_of_pos_left (hvalue j) (hweight j)).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hvalue i) (hweight i)⟩
  rw [← Finset.sum_mul, mul_comm (∑ j, weight j) bound] at hstrict
  exact (not_lt_of_ge hsum) hstrict

end E128Session82f0.CompactSelection
