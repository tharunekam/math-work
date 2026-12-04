import W34Covariance

/-!
# Numerical bounds used in pruning a signed packing

These lemmas supply the exact threshold arithmetic, the retained block-count
bound, and the row-error estimates. The combinatorial deficit identities remain
explicit inputs to these arithmetic results.
-/

open scoped BigOperators

namespace W34PackingNumerics

theorem bad_card_bound
    {ι : Type*} (s : Finset ι) (δ : ι → ℝ) (m Δ : ℝ)
    (hm : 0 < m)
    (hnonneg : ∀ i ∈ s, 0 ≤ δ i)
    (htotal : (∑ i ∈ s, δ i) = 3 * Δ)
    (hdeficit : Δ ≤ m ^ 3 / 10000) :
    let B := s.filter (fun i => m ^ 2 / 10 < δ i)
    (B.card : ℝ) ≤ 3 * m / 1000 := by
  classical
  dsimp only
  let B := s.filter (fun i => m ^ 2 / 10 < δ i)
  change (B.card : ℝ) ≤ 3 * m / 1000
  have hsum : (B.card : ℝ) * (m ^ 2 / 10) ≤ 3 * Δ := by
    calc
      _ = ∑ _i ∈ B, m ^ 2 / 10 := by simp
      _ ≤ ∑ i ∈ B, δ i := by
        apply Finset.sum_le_sum
        intro i hi
        exact le_of_lt (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ s, δ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => hnonneg i hi)
      _ = _ := htotal
  apply (mul_le_mul_right (show 0 < m ^ 2 / 10 by positivity)).mp
  calc
    _ ≤ 3 * Δ := hsum
    _ ≤ 3 * (m ^ 3 / 10000) := by linarith
    _ = (3 * m / 1000) * (m ^ 2 / 10) := by ring

theorem pruned_card_ge_six
    (m b n : ℕ) (hm : 6 ≤ m)
    (hbad : 1000 * b ≤ 3 * m) (hsize : n + b = m) :
    6 ≤ n := by
  omega

theorem pruned_degree_bound
    (m b n d : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hbad : b ≤ 3 * m / 1000) (hsize : n + b = m)
    (hdegree : d ≤ m ^ 2 / 10 + 15 * m * b) :
    d ≤ n ^ 2 / 6 := by
  have hmul := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 15 * m by positivity)
  have hlarge : 997 * m / 1000 ≤ n := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hlarge)
    (show 0 ≤ n + 997 * m / 1000 by positivity)
  nlinarith [sq_nonneg m]

theorem deficit_bound_from_degrees
    {ι : Type*} (s : Finset ι) (δ : ι → ℝ) (Δ : ℝ)
    (htotal : (∑ i ∈ s, δ i) = 3 * Δ)
    (hdegree : ∀ i ∈ s, δ i ≤ (s.card : ℝ) ^ 2 / 6) :
    Δ ≤ (s.card : ℝ) ^ 3 / 18 := by
  have hsum :
      (∑ i ∈ s, δ i) ≤ (s.card : ℝ) * ((s.card : ℝ) ^ 2 / 6) := by
    calc
      _ ≤ ∑ _i ∈ s, (s.card : ℝ) ^ 2 / 6 := Finset.sum_le_sum hdegree
      _ = _ := by simp
  nlinarith

theorem block_count_from_deficit
    (n f Δ : ℝ) (hn : 6 ≤ n)
    (hcover : 18 * f + Δ = n * (n - 1) * (n - 2))
    (hdeficit : Δ ≤ n ^ 3 / 18) :
    n ^ 3 / 36 ≤ f := by
  have hn0 : 0 ≤ n := by linarith
  have hfactor : 0 ≤ n * (n - 6) * (4 * n - 3) :=
    mul_nonneg (mul_nonneg hn0 (by linarith)) (by linarith)
  nlinarith

theorem mixed_pair_abs_bound
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    |-(a + b) / 3 + (c + d) / 4| ≤ (a + b + c + d) / 3 := by
  apply abs_le.mpr
  constructor <;> linarith

theorem row_error_from_deficits
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (E : ι → ι → ℝ)
    (i : ι) (δ : ℝ) (τ : ι → ℝ)
    (hi : i ∈ s) (hδ : 0 ≤ δ)
    (hdiag : E i i = -δ / 9)
    (hoff : ∀ j ∈ s.erase i, |E i j| ≤ τ j / 3)
    (htotal : (∑ j ∈ s.erase i, τ j) = 2 * δ) :
    (∑ j ∈ s, |E i j|) ≤ 7 * δ / 9 := by
  have hOff : (∑ j ∈ s.erase i, |E i j|) ≤ 2 * δ / 3 := by
    calc
      _ ≤ ∑ j ∈ s.erase i, τ j / 3 := Finset.sum_le_sum hoff
      _ = (∑ j ∈ s.erase i, τ j) / 3 := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ = _ := by rw [htotal]
  have hAbs : |E i i| = δ / 9 := by
    rw [hdiag, abs_div, abs_neg, abs_of_nonneg hδ]
    norm_num
  rw [← Finset.sum_erase_add s (fun j => |E i j|) hi, hAbs]
  linarith

theorem mean_error_from_deficits
    (δ dp dn w : ℝ) (hp : 0 ≤ dp) (hn : 0 ≤ dn)
    (htotal : dp + dn = δ) (hmean : 9 * w = dn - dp) :
    |w| ≤ δ / 9 := by
  apply abs_le.mpr
  constructor <;> linarith

end W34PackingNumerics
