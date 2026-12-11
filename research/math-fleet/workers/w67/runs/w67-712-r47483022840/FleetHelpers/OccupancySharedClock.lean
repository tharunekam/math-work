import Mathlib

open scoped BigOperators

namespace FleetHelpers.OccupancySharedClock

/-- Weighted pair-difference covariance identity, without normalization. -/
theorem weighted_pair_identity {ι : Type*} (s : Finset ι) (w f g : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * ((f i - f j) * (g i - g j))) =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) -
        (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i)) := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s,
        ((w i * f i * g i) * w j - (w i * f i) * (w j * g j) -
          (w i * g i) * (w j * f j) + w i * (w j * f j * g j)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring

/-- Nonnegative pair differences imply weighted positive association. -/
theorem weighted_association {ι : Type*} (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hfg : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (f i - f j) * (g i - g j)) :
    (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤
      (∑ i ∈ s, w i) * (∑ i ∈ s, w i * f i * g i) := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      w i * w j * ((f i - f j) * (g i - g j)) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (hfg i hi j hj)
  rw [weighted_pair_identity] at h
  linarith

/-- The normalized common-clock inequality on arbitrary finite ordered samples. -/
theorem monotone_weighted_association {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : (∑ i ∈ s, w i) = 1)
    (hf : Monotone f) (hg : Monotone g) :
    (∑ i ∈ s, w i * f i) * (∑ i ∈ s, w i * g i) ≤
      (∑ i ∈ s, w i * f i * g i) := by
  have h := weighted_association s w f g hw (by
    intro i hi j hj
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf hij)) (sub_nonpos.mpr (hg hij))
    · exact mul_nonneg (sub_nonneg.mpr (hf hji)) (sub_nonneg.mpr (hg hji)))
  simpa only [hn, one_mul] using h

/-- A single shared-clock survival factor is nondecreasing on the unit interval. -/
theorem survival_mono (a p s t : ℝ) (n l : ℕ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (1 - a * (1 - p * s) ^ n) ^ l ≤ (1 - a * (1 - p * t) ^ n) ^ l := by
  have hb : 0 ≤ 1 - p * t := by
    have h := mul_le_mul_of_nonneg_left ht hp
    linarith
  have hbase : 1 - p * t ≤ 1 - p * s := by
    linarith [mul_le_mul_of_nonneg_left hst hp]
  have hbs : 0 ≤ 1 - p * s := hb.trans hbase
  have hbs1 : 1 - p * s ≤ 1 := by
    linarith [mul_nonneg hp hs]
  have hpow : (1 - p * t) ^ n ≤ (1 - p * s) ^ n :=
    pow_le_pow_left₀ hb hbase n
  have hpow1 : (1 - p * s) ^ n ≤ 1 := by
    simpa using pow_le_pow_left₀ hbs hbs1 n
  have h1 : a * (1 - p * s) ^ n ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hpow1 ha
    linarith
  apply pow_le_pow_left₀ (sub_nonneg.mpr h1)
  linarith [mul_le_mul_of_nonneg_left hpow ha]

end FleetHelpers.OccupancySharedClock
