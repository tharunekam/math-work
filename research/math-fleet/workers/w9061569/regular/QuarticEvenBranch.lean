import Mathlib

namespace Erdos552

theorem quartic_even_diagonal (a q₁ q₂ k : ℝ)
    (h₁ : (a + 2) * q₁ = k) (h₂ : (a + 2) * q₂ = k) :
    a = -2 ∨ q₁ = q₂ := by
  have h : (a + 2) * (q₁ - q₂) = 0 := by
    rw [mul_sub, h₁, h₂, sub_self]
  rcases mul_eq_zero.mp h with ha | hq
  · left
    linarith
  · right
    linarith

theorem quartic_even_row (d s l n b μ t q H : ℝ)
    (hl : l = d + s)
    (hH : H = d*t + (d-q)*(b-1))
    (hr : l*l = b*l + μ*(n-d-1) + d*t) :
    (s+q)*b = l*l - μ*(n-d-1) - H - d + q := by
  rw [hl] at hr ⊢
  linarith [hH, hr]

theorem quartic_even_mu (d l w μ : ℝ)
    (hd : 100 ≤ d) (hl : 0 ≤ l) (hl' : l ≤ 3*d/2)
    (hw : d*d-2*d ≤ w) (hm : 0 ≤ μ) (h : μ*w ≤ l*l) :
    μ < 3 := by
  by_contra! hbad
  have hw0 : 0 ≤ w := by nlinarith [mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ d-2 by linarith)]
  have h1 := mul_nonneg (sub_nonneg.mpr hbad) hw0
  have h2 := mul_nonneg (sub_nonneg.mpr hl') (show 0 ≤ 3*d/2+l by linarith)
  have h3 := mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ d-100 by linarith)
  nlinarith

theorem quartic_even_coefficient_lower (d s q l n b μ H : ℝ)
    (hd : 100000000 ≤ d)
    (hs : 4999*d/10000 ≤ s) (hs' : s ≤ d/2)
    (hq : 0 ≤ q) (hq' : q ≤ d)
    (hl : l = d+s) (hn : 0 ≤ n-d-1) (hn' : n-d-1 ≤ d*d)
    (hm : 0 ≤ μ) (hm' : μ ≤ 2)
    (hH : H ≤ d*d/5000)
    (hr : (s+q)*b = l*l - μ*(n-d-1) - H - d + q) :
    165*d/1000 ≤ b := by
  have hd0 : 0 ≤ d := by linarith
  have hs0 : 0 < s+q := by linarith
  have hp := mul_nonneg (sub_nonneg.mpr hm') hn
  have hl0 : 14999*d/10000 ≤ l := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hl0) (show 0 ≤ l+14999*d/10000 by linarith)
  have hdd := mul_nonneg hd0 (show 0 ≤ d/10000-1 by linarith)
  by_contra! hb
  have h1 := mul_lt_mul_of_pos_left hb hs0
  have h2 := mul_nonneg (show 0 ≤ 165*d/1000 by linarith) (show 0 ≤ 3*d/2-(s+q) by linarith)
  nlinarith

theorem quartic_even_coefficient_small_mu (d s q l n b μ H : ℝ)
    (hd : 100000000 ≤ d)
    (hs : 4999*d/10000 ≤ s) (hs' : s ≤ d/2)
    (hq : 0 ≤ q) (hq' : q ≤ d)
    (hl : l = d+s) (hn : 0 ≤ n-d-1) (hn' : n-d-1 ≤ d*d)
    (hm' : μ ≤ 1) (hH : H ≤ d*d/5000)
    (hr : (s+q)*b = l*l - μ*(n-d-1) - H - d + q) :
    82*d/100 ≤ b := by
  have hd0 : 0 ≤ d := by linarith
  have hs0 : 0 < s+q := by linarith
  have hp := mul_nonneg (sub_nonneg.mpr hm') hn
  have hl0 : 14999*d/10000 ≤ l := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hl0) (show 0 ≤ l+14999*d/10000 by linarith)
  have hdd := mul_nonneg hd0 (show 0 ≤ d/10000-1 by linarith)
  by_contra! hb
  have h1 := mul_lt_mul_of_pos_left hb hs0
  have h2 := mul_nonneg (show 0 ≤ 82*d/100 by linarith) (show 0 ≤ 3*d/2-(s+q) by linarith)
  nlinarith

theorem quartic_even_pointwise (d q b t H r : ℝ)
    (hd : 0 < d) (hq : q ≤ d) (hb : d/7 ≤ b-1)
    (ht : 0 ≤ t) (hH : H ≤ 2*d*r)
    (h : H = d*t + (d-q)*(b-1)) :
    d-q ≤ 14*r := by
  have h1 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hq)
  have h2 := mul_nonneg (le_of_lt hd) ht
  have h3 : d*(d-q) ≤ d*(14*r) := by nlinarith
  by_contra! hbad
  have hpos := mul_pos hd (sub_pos.mpr hbad)
  nlinarith [h3, hpos]

theorem quartic_even_coefficient_upper (d s q l n b H : ℝ)
    (hd : 100000000 ≤ d)
    (hs : 4999*d/10000 ≤ s) (hs' : s ≤ d/2)
    (hs'' : d/2-3/2 ≤ s)
    (hq : 998*d/1000 ≤ q) (hq' : q ≤ d)
    (hl : l = d+s) (hn : n = d*d+s+1)
    (hH : 0 ≤ H)
    (hr : (s+q)*b = l*l - 2*(n-d-1) - H - d + q) :
    b ≤ 169*d/1000 := by
  have hd0 : 0 ≤ d := by linarith
  have hsq := mul_nonneg (show 0 ≤ 3*d/2-l by linarith) (show 0 ≤ 3*d/2+l by linarith)
  have hdd := mul_nonneg hd0 (show 0 ≤ d/10000-1 by linarith)
  have hdd' := mul_nonneg hd0 (show 0 ≤ d-100000000 by linarith)
  have hp : 0 < s+q := by linarith
  by_contra! hb
  have h1 := mul_lt_mul_of_pos_left hb hp
  have h2 := mul_nonneg (show 0 ≤ 169*d/1000 by linarith) (show 0 ≤ s+q-14979*d/10000 by linarith)
  nlinarith

theorem quartic_even_geometry_numbers (d : ℝ) (hd : 100000000 ≤ d) :
    3*d/2 < 10*(164*d/1000+1)-45*d/1000 ∧
    170*d/1000 < 2*(156*d/1000)-d/1000-2 ∧
    9*d/1000 < 164*d/1000-36*d/1000 ∧
    8*(170*d/1000+1) < 14999*d/10000 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem quartic_even_trace_gap (n d k r : ℝ)
    (hd : 100000000 ≤ d) (hn : d*d ≤ n)
    (hk : 0 ≤ k) (hk' : k ≤ 60*d) (hr : 10000 ≤ r) :
    k*d < (n-k)*r := by
  have hd0 : 0 ≤ d := by linarith
  have hdd := mul_nonneg hd0 (show 0 ≤ d-100000000 by linarith)
  have hnk : 0 ≤ n-k := by nlinarith
  have h1 := mul_nonneg (sub_nonneg.mpr hr) hnk
  have h2 := mul_nonneg (sub_nonneg.mpr hk') hd0
  nlinarith

theorem quartic_even_srg_elimination (l n b : ℝ)
    (he : 81 = l-2-9*(b-1))
    (hr : l*l = b*l+2*(n-1)) :
    8*l*l+74*l = 18*(n-1) := by
  have h : 9*b = l-74 := by linarith
  have h' : (9*b)*l = (l-74)*l := congrArg (fun x : ℝ => x*l) h
  nlinarith

theorem quartic_even_band_gap (d s l n : ℝ)
    (hd : 2 ≤ d) (hs : d/2-3/2 ≤ s) (hs' : s ≤ d/2)
    (hl : l = d+s) (hn : n = d*d+s+1) :
    18*(n-1) < 8*l*l+74*l := by
  let x : ℝ := d/2-s
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx' : x ≤ 3/2 := by dsimp [x]; linarith
  have hsl : l = 3*d/2-x := by dsimp [x]; linarith
  have hsn : n = d*d+d/2-x+1 := by dsimp [x]; linarith
  rw [hsl, hsn]
  have h1 := mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ 3/2-x by linarith)
  nlinarith [sq_nonneg x]

#print axioms Erdos552.quartic_even_diagonal
#print axioms Erdos552.quartic_even_row
#print axioms Erdos552.quartic_even_mu
#print axioms Erdos552.quartic_even_coefficient_lower
#print axioms Erdos552.quartic_even_coefficient_small_mu
#print axioms Erdos552.quartic_even_pointwise
#print axioms Erdos552.quartic_even_coefficient_upper
#print axioms Erdos552.quartic_even_geometry_numbers
#print axioms Erdos552.quartic_even_trace_gap
#print axioms Erdos552.quartic_even_srg_elimination
#print axioms Erdos552.quartic_even_band_gap

end Erdos552
