import Mathlib

open scoped BigOperators

namespace Erdos552

theorem residual_capture_fraction (x s c : ℝ)
    (hs : 0 < s) (hc : 0 < c) (hl : -c ≤ x) (hu : x ≤ s) :
    0 ≤ max x 0 / s + max (-x) 0 / c ∧
    max x 0 / s + max (-x) 0 / c ≤ 1 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), zero_div, add_zero]
    exact ⟨div_nonneg hx hs.le, (div_le_iff₀ hs).2 (by simpa using hu)⟩
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_div, zero_add]
    exact ⟨div_nonneg (neg_nonneg.mpr hx) hc.le, (div_le_iff₀ hc).2 (by linarith)⟩

theorem residual_capture_pointwise (a f p q eps H : ℝ)
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (he : 0 ≤ eps) (hH : 0 ≤ H)
    (hq : q = 0 ∨ q = 1)
    (hsmall : q = 0 → f ≤ eps ∧ a ≤ H) :
    a*f + a*(1-f)*p ≤ a*q + eps*a + H*p := by
  have hres : 0 ≤ a*(1-f) := mul_nonneg ha (sub_nonneg.mpr hf1)
  rcases hq with hzero | hone
  · obtain ⟨hfe, haH⟩ := hsmall hzero
    have h1 : a*f ≤ eps*a := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hfe)]
    have h2 : a*(1-f) ≤ H := by
      nlinarith [mul_nonneg ha hf]
    have h3 := mul_le_mul_of_nonneg_right h2 hp
    rw [hzero, mul_zero, zero_add]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hp1 hres
    have h2 := mul_nonneg he ha
    have h3 := mul_nonneg hH hp
    rw [hone, mul_one]
    nlinarith

theorem residual_capture_sum {ι : Type*} (s : Finset ι)
    (a f p q : ι → ℝ) (eps H : ℝ)
    (he : 0 ≤ eps) (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i ∈ s, q i = 0 ∨ q i = 1)
    (hsmall : ∀ i ∈ s, q i = 0 → f i ≤ eps ∧ a i ≤ H) :
    (∑ i ∈ s, (a i*f i + a i*(1-f i)*p i)) ≤
      (∑ i ∈ s, a i*q i) + eps*(∑ i ∈ s, a i) + H*(∑ i ∈ s, p i) := by
  calc
    _ ≤ ∑ i ∈ s, (a i*q i + eps*a i + H*p i) :=
      Finset.sum_le_sum fun i hi =>
        residual_capture_pointwise (a i) (f i) (p i) (q i) eps H
          (ha i hi) (hf i hi).1 (hf i hi).2 (hp i hi).1 (hp i hi).2
          he hH (hq i hi) (hsmall i hi)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem residual_capture_additive (a f p : ℝ)
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    a*f+a*(1-f)*p = a*p+a*f*(1-p) ∧
      a*f ≤ a*f+a*(1-f)*p ∧ a*p ≤ a*f+a*(1-f)*p := by
  have h1 := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hf1)) hp
  have h2 := mul_nonneg (mul_nonneg ha hf) (sub_nonneg.mpr hp1)
  constructor
  · ring
  constructor
  · linarith
  · nlinarith

theorem residual_capture_saturated_cap (tau delta : ℝ)
    (h : delta + 6*tau^2 ≤ 1/2) (ht : 1/5 ≤ tau) :
    delta ≤ 13/50 := by
  nlinarith [sq_nonneg (tau-1/5)]

end Erdos552

#print axioms Erdos552.residual_capture_fraction
#print axioms Erdos552.residual_capture_pointwise
#print axioms Erdos552.residual_capture_sum
#print axioms Erdos552.residual_capture_additive
#print axioms Erdos552.residual_capture_saturated_cap
