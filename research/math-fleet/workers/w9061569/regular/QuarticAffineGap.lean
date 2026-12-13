import Mathlib

namespace Erdos552

/-- An integer affine relation with nonnegative entries is incompatible with
    the two mean gaps unless both coefficients vanish. -/
theorem quartic_affine_integer_zero (a h : ℤ) (x y : ℝ)
    (hx : 0 < x) (hy : 0 ≤ y) (hxy : y < x) (hsum : x+y < 1)
    (hh : 0 ≤ h) (hha : 0 ≤ h+a)
    (heq : y = (h : ℝ) + (a : ℝ)*x) : a=0 ∧ h=0 := by
  have hx1 : x < 1 := by linarith
  have hhR : 0 ≤ (h : ℝ) := by exact_mod_cast hh
  have hhaR : 0 ≤ (h : ℝ)+(a : ℝ) := by exact_mod_cast hha
  have ha0 : a=0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn | hp
    · have han : a ≤ -1 := by omega
      have hanR : (a : ℝ) ≤ -1 := by exact_mod_cast han
      have hm := mul_nonneg (show 0 ≤ -(a : ℝ)-1 by linarith) (show 0 ≤ 1-x by linarith)
      nlinarith
    · have hap : 1 ≤ a := by omega
      have hapR : 1 ≤ (a : ℝ) := by exact_mod_cast hap
      have hm := mul_nonneg (show 0 ≤ (a : ℝ)-1 by linarith) (le_of_lt hx)
      nlinarith
  have hh0 : h=0 := by
    by_contra hne
    have hi : 1 ≤ h := by omega
    have hiR : 1 ≤ (h : ℝ) := by exact_mod_cast hi
    rw [ha0] at heq
    push_cast at heq
    linarith
  exact ⟨ha0,hh0⟩

/-- The two exact normalized mean gaps at the nearest-square band. -/
theorem quartic_affine_mean_gap (d s z x y : ℝ)
    (hd : 22 ≤ d) (hs : 10 ≤ s) (hsd : 2*s ≤ d)
    (hz : 0 ≤ z) (hz2 : z^2 ≤ s)
    (hy : 0 ≤ y)
    (hxlo : s*(d-1-z) ≤ (d^2-d)*x)
    (hxhi : (d^2-d)*x ≤ d*s)
    (hyhi : (d^2-d)*y ≤ s^2) :
    0 < x ∧ y < x ∧ x+y < 1 := by
  have hzhalf : z ≤ s/2 := by nlinarith [sq_nonneg (z-2)]
  have hgap : 0 < d-1-z-s := by linarith
  have hprod := mul_pos (show 0 < s by linarith) hgap
  have hD : 0 < d^2-d := by nlinarith [mul_pos (show 0 < d by linarith) (show 0 < d-1 by linarith)]
  have hxy : y < x := by
    by_contra hn
    have hh := mul_nonneg (le_of_lt hD) (show 0 ≤ y-x by linarith)
    nlinarith
  have hcap : d*s+s^2 < d^2-d := by
    have hm := mul_nonneg (show 0 ≤ d-2*s by linarith) (show 0 ≤ 3*d+2*s by linarith)
    have hp := mul_pos (show 0 < d by linarith) (show 0 < d-4 by linarith)
    nlinarith
  have hsum : x+y < 1 := by
    by_contra hn
    have hh := mul_nonneg (le_of_lt hD) (show 0 ≤ x+y-1 by linarith)
    nlinarith
  exact ⟨by linarith,hxy,hsum⟩

/-- A positive distance-two multiplicity contradicts local overlap and the
    triangle-free Moore bound inside a distance neighborhood. -/
theorem quartic_affine_overlap_gap (s k lam : ℝ)
    (hs : 10 ≤ s) (hk : 0 ≤ k) (hk2 : k^2 ≤ s-1)
    (hlam : lam ≤ k/2) (hoverlap : s-2-2*k ≤ lam) : False := by
  have h1 : 0 ≤ 5*k-2*(s-2) := by linarith
  have h2 : 0 ≤ 5*k+2*(s-2) := by linarith
  have hm := mul_nonneg h1 h2
  have hp := mul_nonneg (show 0 ≤ s-10 by linarith) (show 0 ≤ 4*s-1 by linarith)
  nlinarith

/-- The lower-band clique-distance contrast divisibility forces the odd
    square-root gap to divide nine. -/
theorem quartic_affine_clique_divisibility (q d t r : ℤ)
    (hq : q^2=4*d+1) (ht : d=2*t) (hr : r=2*d+1)
    (hdiv : q ∣ r*(t-1)) : q ∣ 9 := by
  rcases hdiv with ⟨k,hk⟩
  refine ⟨q*(4*d-7)-16*k, ?_⟩
  calc
    9 = (4*d+1)*(4*d-7)-16*(r*(t-1)) := by rw [hr,ht]; ring
    _ = q*(q*(4*d-7)-16*k) := by rw [← hq,hk]; ring

end Erdos552

#print axioms Erdos552.quartic_affine_integer_zero
#print axioms Erdos552.quartic_affine_mean_gap
#print axioms Erdos552.quartic_affine_overlap_gap
#print axioms Erdos552.quartic_affine_clique_divisibility
