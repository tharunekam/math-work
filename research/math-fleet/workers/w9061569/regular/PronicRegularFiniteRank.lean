import Mathlib

namespace Erdos552

theorem pronic_regular_finite_support (L u : ℝ)
    (hL : L ≤ 31/4) (hu : u ≤ -1/4 ∨ L ≤ u) :
    L-32*max 0 (-u) ≤ u := by
  rcases hu with h | h
  · have hm : 0 ≤ -u := by linarith
    rw [max_eq_right hm]
    linarith
  · have hm : 0 ≤ max 0 (-u) := le_max_left _ _
    linarith

theorem pronic_regular_finite_error (b e : ℝ)
    (hb : b ≤ 18/100000) (he : e ≤ 24/1000000000000) :
    32*(b+e)+e < 1/100 := by
  linarith

theorem pronic_regular_finite_trace_square (x y : ℝ)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (hx2 : x^2 ≤ 113/50) (hy2 : y^2 ≤ 113/50)
    (hs : 373/100 ≤ x^2+y^2) :
    x^3+y^3 ≤ -(373/100) := by
  have hxn : x ≤ -1 := by
    by_contra! hn
    have h : x^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ x+1 by linarith) (show 0 ≤ 1-x by linarith)]
    linarith
  have hyn : y ≤ -1 := by
    by_contra! hn
    have h : y^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ y+1 by linarith) (show 0 ≤ 1-y by linarith)]
    linarith
  have hc1 : x^3 ≤ -x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -1-x by linarith) (sq_nonneg x)]
  have hc2 : y^3 ≤ -y^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -1-y by linarith) (sq_nonneg y)]
  linarith

theorem pronic_regular_finite_cubic_contradiction (d z : ℝ)
    (hd : 1000000000000 ≤ d)
    (hlo : 9/2-2/d ≤ z)
    (hhi : z ≤ (1501/1000)^3-11-10*(24/100)+17-373/100+320/d) :
    False := by
  have hdp : 0 < d := by linarith
  have hsmall : 1/d ≤ (1:ℝ)/1000000000000 := by
    apply (div_le_iff₀ hdp).2
    linarith
  have h2 : 2/d = 2*(1/d) := by ring
  have h320 : 320/d = 320*(1/d) := by ring
  rw [h2] at hlo
  rw [h320] at hhi
  simp only [one_div] at hsmall hlo
  norm_num at hhi hsmall
  linarith only [hsmall, hlo, hhi]

end Erdos552

#print axioms Erdos552.pronic_regular_finite_support
#print axioms Erdos552.pronic_regular_finite_error
#print axioms Erdos552.pronic_regular_finite_trace_square
#print axioms Erdos552.pronic_regular_finite_cubic_contradiction
