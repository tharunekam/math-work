import Mathlib

open scoped BigOperators

namespace W163.RelativeFeatureCuts

-- The exceptional profile shift need not be zero. Rank distance ensures
-- uniqueness for an arbitrary additive correction of the whole code.
theorem uniqueException {α : Type*} (r : α → ℕ) (m : ℕ)
    (hsep : ∀ a b, a ≠ b → 2 * m ≤ 3 * (r a + r b))
    (a b : α) (ha : 3 * r a < m) (hb : 3 * r b < m) : a = b := by
  by_contra hn
  have hh := hsep a b hn
  omega

-- Finite collision overlap: the second profile mass may be any
-- rearrangement preserving the sum of squares.
theorem collisionOverlap {ι : Type*} (s : Finset ι) (μ ν : ι → ℝ)
    (hs : (∑ i ∈ s, ν i ^ 2) = ∑ i ∈ s, μ i ^ 2) :
    (∑ i ∈ s, μ i * ν i) ≤ ∑ i ∈ s, μ i ^ 2 := by
  have h : 2 * (∑ i ∈ s, μ i * ν i) ≤
      (∑ i ∈ s, μ i ^ 2) + (∑ i ∈ s, ν i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    nlinarith [sq_nonneg (μ i - ν i)]
  rw [hs] at h
  linarith

-- Rearrange the collision-moment inequality after the independent-tuple
-- error is at most half the lower moment.
theorem exceptionalCardBound (p n a b : ℝ)
    (hp : 0 < p) (hn : 0 < n) (hb : b ≤ p / 2)
    (hm : p < a / n + b) : n < (2 * a) / p := by
  have h : p / 2 < a / n := by linarith
  have h' := (lt_div_iff₀ hn).mp h
  apply (lt_div_iff₀ hp).2
  nlinarith only [h']

-- The exact scalar inequality underlying relative Gram packing.
theorem gramPackingBound (r eta eps : ℝ) (hr : 0 < r)
    (h : r ^ 2 * eps ^ 2 ≤ r + r * (r - 1) * eta) :
    r * (eps ^ 2 - eta) ≤ 1 - eta := by
  have hh : r * (r * (eps ^ 2 - eta) - (1 - eta)) ≤ 0 := by
    nlinarith only [h]
  by_contra! hn
  have hpos := mul_pos hr (sub_pos.mpr hn)
  linarith

-- Character decomposition on a pair of feature-profile fibers.
theorem profilePolar (px py qx qy l c : Bool) :
    (((px ^^ py) ^^ ((qx ^^ qy) ^^ l)) ^^ c) =
      ((px ^^ qx) ^^ ((py ^^ qy) ^^ (l ^^ c))) := by
  revert px py qx qy l c
  decide

#print axioms W163.RelativeFeatureCuts.uniqueException
#print axioms W163.RelativeFeatureCuts.collisionOverlap
#print axioms W163.RelativeFeatureCuts.exceptionalCardBound
#print axioms W163.RelativeFeatureCuts.gramPackingBound
#print axioms W163.RelativeFeatureCuts.profilePolar

end W163.RelativeFeatureCuts
