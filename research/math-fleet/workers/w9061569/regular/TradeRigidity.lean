import Mathlib

namespace Erdos552

theorem trade_clean_count (d t a b D : ℤ)
    (hd : 0 < d) (ht : 0 < t) (ha : 0 ≤ a)
    (hceil : d ≤ t^2) (hbudget : 64*D ≤ 825*d^2)
    (haD : a*(4*t)^2 ≤ D) (hb : 8*b*(4*t+1) ≤ 33*d) :
    16*a ≤ 13*d ∧ b ≤ 2*t := by
  have ha1 : 1024*a*d ≤ 825*d^2 := by
    nlinarith [mul_nonneg ha (show 0 ≤ t^2-d by linarith)]
  constructor
  · by_contra h
    have hpos : 0 < 16*a-13*d := by omega
    nlinarith [mul_pos hd hpos, sq_nonneg d]
  · by_contra h
    have hpos : 0 < b-2*t := by omega
    nlinarith [mul_pos ht hpos, mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ t by omega)]

theorem trade_clean_threshold (d t a b : ℤ)
    (ht : 0 < t) (hd : 4096*t ≤ d)
    (ha : 16*a ≤ 13*d) (hb : b ≤ 2*t) :
    a+b < d-8*t := by omega

theorem trade_support_bound (d t m p pj pk : ℤ)
    (ht : 0 < t) (hd : 4096*t ≤ d)
    (hp : 8*p ≤ 33*d) (hj : d-8*t ≤ pj) (hk : d-8*t ≤ pk)
    (hmass : m-2+pj+pk ≤ p) :
    128*m ≤ 273*d := by omega

theorem trade_outside_mass (d t m p pj pk pi : ℤ)
    (hm : 2*d-16*t ≤ m)
    (hp : 8*p ≤ 33*d) (hj : d-8*t ≤ pj) (hk : d-8*t ≤ pk)
    (hmass : m-3+pj+pk+pi ≤ p) :
    8*pi ≤ d+256*t+24 := by omega

theorem trade_moment_bound (d m : ℤ)
    (hd : 0 ≤ d) (hm : d ≤ m) (hu : 128*m ≤ 273*d) :
    16384*m*(m-d) ≤ 39585*d^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 273*d-128*m by omega) (show 0 ≤ m-d by omega),
    mul_nonneg (show 0 ≤ 273*d by omega) (show 0 ≤ 145*d-128*(m-d) by omega)]

theorem trade_anomaly_bound (d t r pi pk : ℤ)
    (ht : 0 < t) (hd : 4096*t ≤ d)
    (hi : 8*pi ≤ d+256*t+24) (hk : 8*pk ≤ d+256*t+24)
    (hcap : d-r ≤ pi+pk) :
    32*(r-1) ≥ 23*d := by omega

theorem trade_heavy_bound (d t r p l e : ℤ)
    (ht : 0 < t) (hd : 4096*t ≤ d)
    (hp : 8*p ≤ 33*d) (hl : 2*d-16*t-6 ≤ l)
    (he : e ≤ p-2*l) (hcap : d-r ≤ 1+e) :
    32*(r-1) ≥ 27*d := by omega

theorem trade_anomaly_count (d D x : ℤ)
    (hd : 0 < d) (hD : 16384*D ≤ 39585*d^2)
    (hx : x*(23*d)^2 ≤ 1024*D) :
    x ≤ 4 := by
  by_contra h
  have h5 : 0 ≤ x-5 := by omega
  nlinarith [mul_nonneg h5 (sq_nonneg d), mul_pos hd hd]

theorem trade_anomaly_exclusion (d D : ℤ)
    (hd : 0 < d) (hD : 16384*D ≤ 39585*d^2)
    (hfour : 2516*d^2 ≤ 1024*D) : False := by
  nlinarith [mul_pos hd hd]

theorem trade_alpha_beta (alpha beta : ℝ)
    (ha : alpha = -1 ∨ alpha = 0 ∨ alpha = 1) (hab : alpha*beta=1) :
    (alpha = -1 ∨ alpha = 1) ∧ beta=alpha := by
  rcases ha with h|h|h <;> subst alpha <;> norm_num at * <;> linarith

theorem trade_cardinality (d l p alpha beta : ℝ)
    (ha : alpha = -1 ∨ alpha = 1) (hb : beta=alpha)
    (hm : alpha^2+beta^2*l/2=d-1) (hp : p=2*l) :
    l=2*d-4 ∧ p=4*d-8 := by
  subst beta
  rcases ha with h|h <;> subst alpha <;> norm_num at hm <;> constructor <;> linarith

theorem trade_repair_entry (alpha ui uj ai aj : ℝ) (ha : alpha^2=1) :
    ui*aj+ai*uj-alpha*(alpha*(ui+ai)*uj+ui*alpha*(uj+aj))+2*alpha^2*ui*uj=0 := by
  calc
    _ = (1-alpha^2)*(ui*aj+ai*uj) := by ring
    _ = 0 := by rw [ha]; ring

theorem trade_nonplane_cycles (q p cycles : ℤ)
    (hp : 33*(q+1) < 8*p) (hc : p ≤ 20*cycles) :
    33*(q+1) < 160*cycles := by omega

end Erdos552

#print axioms Erdos552.trade_clean_count
#print axioms Erdos552.trade_clean_threshold
#print axioms Erdos552.trade_support_bound
#print axioms Erdos552.trade_outside_mass
#print axioms Erdos552.trade_moment_bound
#print axioms Erdos552.trade_anomaly_bound
#print axioms Erdos552.trade_heavy_bound
#print axioms Erdos552.trade_anomaly_count
#print axioms Erdos552.trade_anomaly_exclusion
#print axioms Erdos552.trade_alpha_beta
#print axioms Erdos552.trade_cardinality
#print axioms Erdos552.trade_repair_entry
#print axioms Erdos552.trade_nonplane_cycles
