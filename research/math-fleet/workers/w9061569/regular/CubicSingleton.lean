import Mathlib

namespace Erdos552

theorem cubic_singleton_norm (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : 1 ≤ x*y*z) : 3 ≤ x+y+z := by
  by_contra! hs
  have hzpos : 0 < z := by
    by_contra! h
    have hz0 : z = 0 := le_antisymm h hz
    rw [hz0, mul_zero] at hp
    linarith
  have hsz : 0 ≤ x+y := add_nonneg hx hy
  have ht : x+y < 3-z := by linarith
  have ha : 0 < (3-z)-(x+y) := by linarith
  have hb : 0 < (3-z)+(x+y) := by linarith
  have hsq : (x+y)^2 < (3-z)^2 := by
    nlinarith [mul_pos ha hb]
  have hfour : 4*(x*y*z) ≤ (x+y)^2*z := by
    nlinarith [mul_nonneg (sq_nonneg (x-y)) hz]
  have hq := mul_lt_mul_of_pos_right hsq hzpos
  have hr : (3-z)^2*z ≤ 4 := by
    have hnon : 0 ≤ 4-z := by linarith
    nlinarith [mul_nonneg (sq_nonneg (z-1)) hnon]
  linarith

theorem cubic_singleton_centered_variance (a b c : ℝ)
    (hp : 1 ≤ a^2*b^2*c^2) (ht : (a+b+c)^2 ≤ 1) :
    8/3 ≤ a^2+b^2+c^2-(a+b+c)^2/3 := by
  have h := cubic_singleton_norm (a^2) (b^2) (c^2)
    (sq_nonneg a) (sq_nonneg b) (sq_nonneg c) hp
  linarith

theorem cubic_singleton_integral_norm (a b c : ℝ) (p : ℤ)
    (hp : p ≠ 0) (he : a*b*c = (p : ℝ)) :
    1 ≤ a^2*b^2*c^2 := by
  have h : p ≤ -1 ∨ 1 ≤ p := by omega
  have h₂ : (1 : ℤ) ≤ p^2 := by
    rcases h with h | h
    · nlinarith
    · nlinarith
  have h₃ : (1 : ℝ) ≤ (p : ℝ)^2 := by exact_mod_cast h₂
  calc
    1 ≤ (p : ℝ)^2 := h₃
    _ = a^2*b^2*c^2 := by rw [← he]; ring

theorem cubic_singleton_density_cases (C : ℤ) (ρ : ℝ)
    (hlo : 0 ≤ ρ) (hhi : ρ ≤ 1) (h : ρ = 1+(C : ℝ)/2) :
    ρ = 0 ∨ ρ = 1/2 ∨ ρ = 1 := by
  have hcl : (-2 : ℝ) ≤ (C : ℝ) := by linarith
  have hch : (C : ℝ) ≤ 0 := by linarith
  have hcl' : (-2 : ℤ) ≤ C := by exact_mod_cast hcl
  have hch' : C ≤ 0 := by exact_mod_cast hch
  have hc : C = -2 ∨ C = -1 ∨ C = 0 := by omega
  rcases hc with hc | hc | hc
  · left
    rw [hc] at h
    norm_num at h
    exact h
  · right; left
    rw [hc] at h
    norm_num at h
    linarith
  · right; right
    rw [hc] at h
    norm_num at h
    exact h

theorem cubic_singleton_near_square_gap (a b c e α : ℝ)
    (ha : 0 ≤ α) (hs : a+b = -1)
    (hn : (15/32)^2 ≤ (a+1/2)^2)
    (he : a^2+b^2+c^2+e^2 = 3/2-2*α) :
    3/8 < a^2+b^2-c^2-e^2 := by
  have hpair : a^2+b^2 = 2*(a+1/2)^2+1/2 := by
    rw [show b = -1-a by linarith]
    ring
  linarith

theorem cubic_singleton_cap_margin (c : ℝ)
    (hc : 0 ≤ c) (h : 8*c^2 ≤ 1) : c < 3/8 := by
  by_contra! hge
  have h₁ : 0 ≤ c-3/8 := by linarith
  have h₂ : 0 ≤ c+3/8 := by linarith
  nlinarith [mul_nonneg h₁ h₂]

end Erdos552

#print axioms Erdos552.cubic_singleton_norm
#print axioms Erdos552.cubic_singleton_centered_variance
#print axioms Erdos552.cubic_singleton_integral_norm
#print axioms Erdos552.cubic_singleton_density_cases
#print axioms Erdos552.cubic_singleton_near_square_gap
#print axioms Erdos552.cubic_singleton_cap_margin
