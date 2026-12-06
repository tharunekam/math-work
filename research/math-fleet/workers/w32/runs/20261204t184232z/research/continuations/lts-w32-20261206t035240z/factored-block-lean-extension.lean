import Mathlib

namespace Fleet661
open scoped BigOperators

/-- Exact diagonal correction for a split-prime block. Here a p is the reciprocal
of a prime, and g p is 1 or p according to its occurrence in a displacement norm.
The identity is valid without those additional restrictions. -/
theorem factored_block_local_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a g : ι → ℝ) :
    (∑ p ∈ s, ∑ q ∈ s,
      if p = q then 2*g p*(a p)^2 else 4*a p*a q) =
      4*(∑ p ∈ s, a p)^2 - 2*(∑ p ∈ s, (a p)^2) +
        2*(∑ p ∈ s, (g p-1)*(a p)^2) := by
  classical
  have hrow (p : ι) (hp : p ∈ s) :
      (∑ q ∈ s, if p = q then 2*g p*(a p)^2 else 4*a p*a q) =
        4*a p*(∑ q ∈ s, a q) + (2*g p-4)*(a p)^2 := by
    calc
      _ = ∑ q ∈ s, (4*a p*a q +
          if q = p then (2*g p-4)*(a p)^2 else 0) := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases he : q = p
        · subst q
          simp <;> ring
        · have he' : p ≠ q := Ne.symm he
          simp [he, he']
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [hp]
  have hc :
      (∑ p ∈ s, (2*g p-4)*(a p)^2) =
        -2*(∑ p ∈ s, (a p)^2) +
          2*(∑ p ∈ s, (g p-1)*(a p)^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  calc
    _ = ∑ p ∈ s, (4*a p*(∑ q ∈ s, a q) +
          (2*g p-4)*(a p)^2) :=
      Finset.sum_congr rfl hrow
    _ = (∑ p ∈ s, 4*a p)*(∑ q ∈ s, a q) +
          ∑ p ∈ s, (2*g p-4)*(a p)^2 := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = _ := by
      rw [← Finset.mul_sum, hc]
      ring

/-- Pairwise divisor product budget after expansion of the square. -/
theorem factored_block_budget_mono (S0 S1 M0 M1 R : ℝ)
    (h0 : S0 ≤ M0) (h1 : S1 ≤ M1) :
    2*S0 + 8*R^2*S1 ≤ 2*M0 + 8*R^2*M1 := by
  exact add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num))
    (mul_le_mul_of_nonneg_left h1 (by positivity))

end Fleet661
