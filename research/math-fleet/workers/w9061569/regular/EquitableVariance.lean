import Mathlib

namespace Erdos552

theorem adjusted_variance_round_upper (s w c delta : ℝ)
    (hs : 2 ≤ s) (hd : 0 ≤ delta)
    (hcw : c ≤ w) (he : c = w*(w-1)-s*s+1+delta) :
    w ≤ s+1 := by
  by_contra! hn
  have hp := mul_pos (show 0 < w-s-1 by linarith)
    (show 0 < w+s-1 by linarith)
  nlinarith only [hp,he,hcw,hd]

theorem adjusted_variance_round_lower (s w c delta : ℝ)
    (hs : 2 ≤ s) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (hd : 0 ≤ delta) (hsmall : 8*s*delta ≤ 1)
    (he : c = w*(w-1)-s*s+1+delta) :
    s+2*delta < w := by
  by_contra! hn
  have hp := mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ s+2*delta+w-1 by linarith)
  have h0 := mul_nonneg (show 0 ≤ s-2 by linarith) hd
  have hd1 : delta ≤ 1/16 := by nlinarith only [h0,hsmall]
  have hsq := mul_nonneg hd (show 0 ≤ 1/16-delta by linarith)
  nlinarith only [hp,hsmall,hsq,hd,hs,he,hc]

theorem adjusted_variance_integer_round (s z : ℤ) (w delta : ℝ)
    (hd : delta ≤ 1/16)
    (hl : (s : ℝ)+2*delta < w) (hu : w ≤ (s : ℝ)+1)
    (hr : |w-(z : ℝ)| ≤ 2*delta) : z=s+1 := by
  have hh := abs_le.mp hr
  have h1 : (s : ℝ) < (z : ℝ) := by linarith
  have h2 : (z : ℝ) < (s : ℝ)+2 := by linarith
  have h1' : s < z := by exact_mod_cast h1
  have h2' : z < s+2 := by exact_mod_cast h2
  omega

theorem adjusted_variance_difference (d s z c delta alpha x y : ℝ)
    (hd : 0 < d) (hs : 0 ≤ s) (hv : 0 ≤ delta)
    (ha : 0 ≤ alpha) (ha2 : 2*alpha ≤ 1)
    (hbudget : d/2 ≤ alpha*(z-c))
    (hcap : z-c ≤ d+4*s*delta) (hz : z ≤ 3*d/2)
    (hxy : x-y=z*(1-2*alpha)) : x-y ≤ 6*s*delta := by
  have h1 := mul_nonneg ha (sub_nonneg.mpr hcap)
  have h2 := mul_nonneg (sub_nonneg.mpr ha2) (mul_nonneg hs hv)
  have h3 : d*(1-2*alpha) ≤ 4*s*delta := by
    nlinarith only [h1,h2,hbudget]
  have h4 := mul_nonneg (sub_nonneg.mpr hz)
    (show 0 ≤ 1-2*alpha by linarith)
  nlinarith only [h3,h4,hxy]

theorem adjusted_variance_equal_counts (s delta x y : ℝ) (p q : ℤ)
    (hs : 2 ≤ s) (hd : 0 ≤ delta) (hsmall : 8*s*delta ≤ 1)
    (hxy : y ≤ x) (hcap : x-y ≤ 6*s*delta)
    (hr : |x-(p : ℝ)|+|y-(q : ℝ)| ≤ 2*delta) : p=q := by
  have h0 := mul_nonneg (show 0 ≤ s-2 by linarith) hd
  have h1 : (6*s+2)*delta < 1 := by nlinarith only [h0,hsmall]
  have h2 := le_abs_self (x-(p : ℝ))
  have h3 := neg_le_abs (x-(p : ℝ))
  have h4 := le_abs_self (y-(q : ℝ))
  have h5 := neg_le_abs (y-(q : ℝ))
  have h6 : (p : ℝ) < (q : ℝ)+1 := by linarith
  have h7 : (q : ℝ) < (p : ℝ)+1 := by nlinarith only [h0,hsmall,hxy,hr,h2,h5]
  have h6' : p<q+1 := by exact_mod_cast h6
  have h7' : q<p+1 := by exact_mod_cast h7
  omega

theorem adjusted_even_rounding_contradiction (s t p q : ℤ)
    (hs : s=2*t) (he : p=q) (hsum : p+q=2*s^2+s+1) : False := by
  omega

theorem adjusted_balanced_handshake (s a x p q : ℤ)
    (horder : 2*a=4*s^4+s^2+1)
    (hx : 2*x=2*s^2+s+1)
    (hl : a*(2*s^2-x)=2*p)
    (hh : a*(2*s^2+1-x)=2*q) : False := by
  have ha : a=2*(q-p) := by nlinarith only [hl,hh]
  let t := x-s^2-1
  have hst : s=2*t+1 := by dsimp [t]; linarith only [hx]
  have hmod : s^2+1=4*(t*t+t)+2 := by rw [hst]; ring
  have hfour : 4*(q-p-s^4-(t*t+t))=2 := by
    nlinarith only [ha,horder,hmod]
  omega

end Erdos552

#print axioms Erdos552.adjusted_variance_round_upper
#print axioms Erdos552.adjusted_variance_round_lower
#print axioms Erdos552.adjusted_variance_integer_round
#print axioms Erdos552.adjusted_variance_difference
#print axioms Erdos552.adjusted_variance_equal_counts
#print axioms Erdos552.adjusted_even_rounding_contradiction
#print axioms Erdos552.adjusted_balanced_handshake
