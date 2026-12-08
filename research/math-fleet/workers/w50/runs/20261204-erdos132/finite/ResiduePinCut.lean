import Mathlib

namespace Erdos132.ResiduePinCut

open scoped BigOperators

/-- The number of equal-radius crossing pairs from one pin is controlled by
the cut size and the variance of its radius-class population. The scaled
form is division-free, including for non-integral real class weights. -/
theorem variance_cut {ι : Type*} (S : Finset ι) (f j : ι → ℝ)
    (q m k : ℝ) (hq : 0 < q) (hcard : (S.card : ℝ) = q)
    (hf : ∑ i ∈ S, f i = m) (hj : ∑ i ∈ S, j i = k) :
    4 * q * (∑ i ∈ S, j i * (f i - j i)) ≤
      4 * k * (m - k) + q * (∑ i ∈ S, f i ^ 2) - m ^ 2 := by
  classical
  let b : ℝ := 2 * k - m
  have hs : 0 ≤ ∑ i ∈ S, (q * (2 * j i - f i) - b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (∑ i ∈ S, (q * (2 * j i - f i) - b) ^ 2) =
      q ^ 2 * (∑ i ∈ S, f i ^ 2) -
        (4 * q ^ 2) * (∑ i ∈ S, j i * (f i - j i)) -
        (4 * q * b) * k + (2 * q * b) * m + q * b ^ 2 := by
    calc
      _ = ∑ i ∈ S, (q ^ 2 * f i ^ 2 -
          (4 * q ^ 2) * (j i * (f i - j i)) -
          (4 * q * b) * j i + (2 * q * b) * f i + b ^ 2) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hj, hf, hcard, nsmul_eq_mul]
  rw [he] at hs
  dsimp [b] at hs
  by_contra! h
  have hn : 4 * k * (m-k) + q * (∑ i ∈ S, f i^2) - m^2 -
      4 * q * (∑ i ∈ S, j i * (f i - j i)) < 0 := by linarith
  have hn' := mul_neg_of_pos_of_neg hq hn
  nlinarith

/-- With b vacant positions in an otherwise balanced q-by-r array, the
number of unordered pairs available beyond the pin demand is b choose two. -/
theorem near_balanced_slack (p q r b : ℝ) (h : p * (r-1) = q*r-1) :
    (q*r-b)*(q*r-b-1) -
      p*(q*r*(r-1)-2*b*(r-1)) = b*(b-1) := by
  linear_combination (2*b - q*r) * h

end Erdos132.ResiduePinCut
