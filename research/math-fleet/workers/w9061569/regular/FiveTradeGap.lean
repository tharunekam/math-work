import Mathlib
namespace Erdos552

theorem five_clean_count (d t a b D : ℤ)
    (hd : 0 < d) (ht : 0 < t) (ha : 0 ≤ a)
    (hceil : d ≤ t^2) (hbudget : D ≤ 20*d^2)
    (haD : a*(5*t)^2 ≤ D) (hb : b*(5*t+1) ≤ 5*d) :
    5*a ≤ 4*d ∧ b ≤ t := by
  have ha1 : 25*a*d ≤ 20*d^2 := by
    nlinarith [mul_nonneg ha (show 0 ≤ t^2-d by linarith)]
  constructor
  · by_contra h
    have hpos : 0 < 5*a-4*d := by omega
    nlinarith [mul_pos hd hpos]
  · by_contra h
    have hpos : 0 < b-t := by omega
    have hbpos : 0 ≤ b := by omega
    nlinarith [mul_pos ht hpos]

theorem five_clean_threshold (d t a b : ℤ)
    (ht : 0 < t) (hd : 4096*t ≤ d)
    (ha : 5*a ≤ 4*d) (hb : b ≤ t) :
    a+b < d-10*t := by omega

theorem five_anomaly_pair (d t h m p pj pk pi pl r : ℤ)
    (ht : 1 ≤ t) (hh : t ≤ h)
    (hm : 2*d-20*t ≤ m) (hp : p ≤ 5*d-100*h)
    (hj : d-10*t ≤ pj) (hk : d-10*t ≤ pk)
    (hs : m-4+pj+pk+pi+pl ≤ p)
    (hcap : d-r ≤ pi+pl) :
    50*h ≤ r-1 := by omega

theorem five_anomaly_count (h x D : ℤ)
    (hh : 0 < h) (hD : D ≤ 20*h^3)
    (hx : x*(50*h)^2 ≤ D) :
    125*x ≤ h := by
  by_contra hn
  have hp : 0 < 125*x-h := by omega
  have hh2 : 0 < h^2 := by positivity
  nlinarith [mul_pos hp hh2]

theorem five_light_nonempty (d t h x l : ℤ)
    (ht : 1 ≤ t) (hd : 4096*t ≤ d) (hh : h ≤ d)
    (hx : 125*x ≤ h) (hl : 2*d-20*t-2-x ≤ l) :
    0 < l := by omega

theorem five_zero_branch (d t h x l e p : ℤ)
    (ht : 1 ≤ t) (hh : t ≤ h) (hx : x ≤ h)
    (hl : 2*d-20*t-2-x ≤ l) (he : 2*d-4-x ≤ 2*e)
    (hp : p ≤ 5*d-100*h) (hmass : 2*l+e ≤ p) :
    False := by omega

theorem five_anomaly_incidence (d x r a b c P M pi : ℤ)
    (hr : r ≤ x+4+a+b) (he : d-r ≤ x-1+c+P)
    (hz : a+b+P=M) (hm : M ≤ pi) :
    d ≤ 2*x+3+c+pi := by omega

theorem five_nonzero_branch (d t h x l e c pi m p pj pk : ℤ)
    (ht : 1 ≤ t) (hh : t ≤ h) (hx : x ≤ h)
    (hl : 2*d-20*t-2-x ≤ l) (hnorm : l ≤ 2*(d-1-e))
    (hc : c ≤ 1+e) (hm : 2*d-20*t ≤ m)
    (hp : p ≤ 5*d-100*h) (hj : d-10*t ≤ pj) (hk : d-10*t ≤ pk)
    (hmass : m-3+pj+pk+pi ≤ p)
    (hinc : d ≤ 2*x+3+c+pi) :
    False := by omega

theorem five_nonplane_cycles (d h p cycles : ℤ)
    (hp : 5*d-100*h < p) (hc : p ≤ 20*cycles) :
    5*d-100*h < 20*cycles := by omega

end Erdos552
#print axioms Erdos552.five_clean_count
#print axioms Erdos552.five_clean_threshold
#print axioms Erdos552.five_anomaly_pair
#print axioms Erdos552.five_anomaly_count
#print axioms Erdos552.five_light_nonempty
#print axioms Erdos552.five_zero_branch
#print axioms Erdos552.five_anomaly_incidence
#print axioms Erdos552.five_nonzero_branch
#print axioms Erdos552.five_nonplane_cycles
