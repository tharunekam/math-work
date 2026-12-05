import Mathlib

namespace MO121687Supplement

open scoped BigOperators

def prefixSums {n : ℕ} (y : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => i ≤ k), y i

def pulse {n : ℕ} (j : Fin n) (i : Fin n) : ℝ :=
  if j = i then 1 else 0

@[simp] theorem prefix_pulse {n : ℕ} (j k : Fin n) :
    prefixSums (pulse j) k = if j ≤ k then 1 else 0 := by
  classical
  simp [prefixSums, pulse, Finset.sum_ite_eq]

theorem prefix_sub {n : ℕ} (u v : Fin n → ℝ) :
    prefixSums (u - v) = prefixSums u - prefixSums v := by
  funext k
  simp [prefixSums, Finset.sum_sub_distrib]

end MO121687Supplement
