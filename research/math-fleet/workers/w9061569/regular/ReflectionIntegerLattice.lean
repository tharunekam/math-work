import Mathlib

namespace Erdos552

theorem reflection_integer_nearest (k : ℤ) (a r : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    (a-r)^2 ≤ ((k : ℝ)+a-r)^2 ∧ (a-r)^2 ≤ ((k : ℝ)-a-r)^2 := by
  by_cases hk : 0 < k
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    constructor
    · have h := mul_nonneg (show 0 ≤ (k : ℝ) by linarith)
        (show 0 ≤ (k : ℝ)+2*a-2*r by linarith)
      nlinarith only [h]
    · have h := mul_nonneg (show 0 ≤ (k : ℝ)-2*a by linarith)
        (show 0 ≤ (k : ℝ)-2*r by linarith)
      nlinarith only [h]
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    constructor
    · by_cases hz : k = 0
      · simp [hz]
      · have hk'' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        have h := mul_nonneg_of_nonpos_of_nonpos hk'
          (show (k : ℝ)+2*a-2*r ≤ 0 by linarith)
        nlinarith only [h]
    · have h := mul_nonneg_of_nonpos_of_nonpos
        (show (k : ℝ)-2*a ≤ 0 by linarith)
        (show (k : ℝ)-2*r ≤ 0 by linarith)
      nlinarith only [h]

theorem reflection_integer_even_zero_small (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    2*(4+4*r^2)-2*(4+8*r) ≤ 8*r^2 ∧
    4*(4+4*r^2)-2*(4+8*r) ≤ 4+16*(1/2-r)^2 ∧
    6*(4+4*r^2)-2*(4+8*r) ≤ 16 := by
  have h := mul_nonneg hr (show 0 ≤ 1/2-r by linarith)
  exact ⟨by nlinarith only [hr], by ring_nf; norm_num, by nlinarith only [h,hr]⟩

theorem reflection_integer_even_one_small (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    2*(4+4*r^2)-8 ≤ 2+8*(1/2-r)^2 ∧
    4*(4+4*r^2)-8 ≤ 8+16*r^2 := by
  exact ⟨by nlinarith only [hr'], by ring_nf; norm_num⟩

theorem reflection_integer_odd_small (r : ℝ) (hr : 0 ≤ r) :
    (4+4*r^2)-4-(4+8*r) ≤ 4*r^2 ∧
    3*(4+4*r^2)-4-(4+8*r) ≤ 8/3+12*(r-1/3)^2 ∧
    5*(4+4*r^2)-4-(4+8*r) ≤ 56/5+20*(r-1/5)^2 := by
  exact ⟨by nlinarith only [hr], by ring_nf; norm_num, by ring_nf; norm_num⟩

theorem reflection_integer_long (l r : ℝ) (hl : 3 ≤ l)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    ((4 ≤ l) → 2*l*(4+4*r^2)-2*(4+8*r) ≤ 2*l*(l^2-1)/3) ∧
    (2*l*(4+4*r^2)-8 ≤ 2*l*(l^2-1)/3+2*l) ∧
    ((2*l+1)*(4+4*r^2)-4-(4+8*r) ≤ (2*l^3+3*l^2+l)/3) := by
  have h0 := mul_nonneg (show 0 ≤ 1/2-r by linarith) (show 0 ≤ 1/2+r by linarith)
  have h1 : 4+4*r^2 ≤ 5 := by nlinarith only [h0]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*l by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*l+1 by linarith)
  constructor
  · intro hl'
    have h := mul_nonneg (mul_nonneg (show 0 ≤ l by linarith)
      (show 0 ≤ l-4 by linarith)) (show 0 ≤ l+4 by linarith)
    nlinarith only [h,h2,hr]
  constructor
  · have h := mul_nonneg (mul_nonneg (show 0 ≤ l-3 by linarith)
      (show 0 ≤ l-1 by linarith)) (show 0 ≤ l+4 by linarith)
    nlinarith only [h,h2]
  · have h4 : 0 ≤ 2*l^2+9*l-2 := by nlinarith [sq_nonneg l]
    have h := mul_nonneg (show 0 ≤ l-3 by linarith) h4
    nlinarith only [h,h3,hr]

theorem reflection_integer_debit (r n s0 s1 E k : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hn : 0 ≤ n) (hs : 0 ≤ s1)
    (hs' : 2*s1 ≤ n) (hk : k ≤ 4*r^2) (hk' : k ≤ 4*(1/2-r)^2)
    (hE : (4+4*r^2)*n-4*s0-(4+8*r)*s1 ≤ E) :
    4*n-4*s0-6*s1+k*n ≤ E := by
  by_cases h : r ≤ 1/4
  · have h1 := mul_le_mul_of_nonneg_right hk hn
    have h2 := mul_nonneg (show 0 ≤ 2-8*r by linarith) hs
    nlinarith only [h1,h2,hE]
  · have h1 := mul_le_mul_of_nonneg_right hk' hn
    have h2 := mul_le_mul_of_nonneg_left hs' (show 0 ≤ 8*r-2 by linarith)
    nlinarith only [h1,h2,hE]

theorem reflection_integer_short_debit (k : ℝ) (hk : k ≤ 1/4) :
    4-4-6+k ≤ 0 ∧ 4*2-6*2+k*2 ≤ 0 := by
  constructor <;> linarith

theorem reflection_integer_graph_debit (s0 s1 q a E k b sigma : ℝ)
    (h0 : s0 ≤ q) (h1 : s1 ≤ q) (hE : E ≤ sigma-2*a)
    (h : 4-4*s0-6*s1+k*b ≤ E) :
    (4-sigma+2*a+k*b)/10 ≤ q := by linarith only [h0,h1,hE,h]

theorem reflection_integer_graph_plane (s0 s1 q a E r sigma : ℝ) (hr : 0 ≤ r)
    (h0 : s0 ≤ q) (h1 : s1 ≤ q) (hE : E ≤ sigma-2*a)
    (h : 4+4*r^2-4*s0-(4+8*r)*s1 ≤ E) :
    4+4*r^2-sigma+2*a ≤ (8+8*r)*q := by
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4+8*r by linarith)
  nlinarith only [h0,h2,hE,h]

theorem reflection_integer_uniform (r q a c : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h : 5/2+4*r^2+2*a ≤ (8+8*r)*q) (hc : c^2+2*c=5/8) :
    c ≤ q := by
  by_contra! hn
  have hm := mul_lt_mul_of_pos_left hn (show 0 < 8+8*r by linarith)
  nlinarith only [h,hm,ha,hc,sq_nonneg (r-c)]

end Erdos552

#print axioms Erdos552.reflection_integer_nearest
#print axioms Erdos552.reflection_integer_even_zero_small
#print axioms Erdos552.reflection_integer_even_one_small
#print axioms Erdos552.reflection_integer_odd_small
#print axioms Erdos552.reflection_integer_long
#print axioms Erdos552.reflection_integer_debit
#print axioms Erdos552.reflection_integer_short_debit
#print axioms Erdos552.reflection_integer_graph_debit
#print axioms Erdos552.reflection_integer_graph_plane
#print axioms Erdos552.reflection_integer_uniform
