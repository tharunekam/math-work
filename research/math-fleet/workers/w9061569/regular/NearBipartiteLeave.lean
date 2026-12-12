import Mathlib

namespace Erdos552

theorem near_bipartite_integer_point (z k : ℤ) :
    0 ≤ (z-k)*(z-k-1) := by
  by_cases h : z ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem near_bipartite_lattice_round (x v : ℝ) (h0 : 0 ≤ x)
    (h2 : x ≤ 2) (hv : x*(2-x) ≤ v) :
    min x (2-x) ≤ v := by
  by_cases h : x ≤ 1
  · rw [min_eq_left (by linarith : x ≤ 2-x)]
    have hp := mul_nonneg h0 (sub_nonneg.mpr h)
    nlinarith only [hp,hv]
  · rw [min_eq_right (by linarith : 2-x ≤ x)]
    have hp := mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ x-1)
    nlinarith only [hp,hv]

theorem near_bipartite_group_round (a q p n ep em vp vm : ℝ)
    (hn : 0 ≤ n) (hp : n ≤ 2*p) (hm : n ≤ 2*(1-p))
    (hep : |ep| ≤ vp) (hem : |em| ≤ vm)
    (ha : 2*(a-q)=ep-em) :
    n*|a-q| ≤ p*vp+(1-p)*vm := by
  have hp' := abs_le.mp hep
  have hm' := abs_le.mp hem
  have hvp : 0 ≤ vp := le_trans (abs_nonneg _) hep
  have hvm : 0 ≤ vm := le_trans (abs_nonneg _) hem
  have habs : |a-q| ≤ (vp+vm)/2 := by
    apply abs_le.mpr
    constructor <;> linarith only [ha,hp'.1,hp'.2,hm'.1,hm'.2]
  have h1 := mul_le_mul_of_nonneg_left habs hn
  have h2 := mul_le_mul_of_nonneg_right hp hvp
  have h3 := mul_le_mul_of_nonneg_right hm hvm
  nlinarith only [h1,h2,h3]

theorem near_bipartite_variance_cancel (g v M w : ℝ)
    (hv : 0 ≤ v) (hM : 0 ≤ M) (hw : 0 ≤ w)
    (h : g^2*v^2 ≤ 16*M*v*w) :
    g^2*v ≤ 16*M*w := by
  by_cases hz : v=0
  · rw [hz,mul_zero]
    positivity
  · have hp : 0 < v := lt_of_le_of_ne hv (Ne.symm hz)
    by_contra! hn
    have hpos := mul_pos (sub_pos.mpr hn) hp
    nlinarith only [h,hpos]

theorem near_bipartite_centered_energy (M a r m eps v : ℝ)
    (hr : 0 ≤ r) (hm : |m| ≤ 1) (he : r*|m| ≤ eps)
    (hv : 0 ≤ v)
    (h : (1-m^2)*(M-a^2)=2*eps+v-2*r*m^2) :
    0 ≤ (1-m^2)*(M-a^2) ∧ (1-m^2)*(M-a^2) ≤ 2*eps+v := by
  have h1 := mul_nonneg (abs_nonneg m) (sub_nonneg.mpr hm)
  have h2 : |m|^2=m^2 := sq_abs m
  have h3 : m^2 ≤ |m| := by nlinarith only [h1,h2]
  have h4 := mul_le_mul_of_nonneg_left h3 hr
  have h5 := mul_nonneg hr (sq_nonneg m)
  constructor <;> nlinarith only [h,he,h4,h5,hv]

theorem near_bipartite_square_distance (M a q s u v : ℝ)
    (ha : |a| ≤ s) (hqa : |a-q| ≤ 1)
    (hv : |a-q| ≤ v) (hu0 : 0 ≤ M-a^2)
    (hu : M-a^2 ≤ u) :
    |M-q^2| ≤ u+(2*s+1)*v := by
  have ha' := abs_le.mp ha
  have hqa' := abs_le.mp hqa
  have hs : |a+q| ≤ 2*s+1 := by
    apply abs_le.mpr
    constructor <;> linarith only [ha'.1,ha'.2,hqa'.1,hqa'.2]
  have hp := mul_le_mul hv hs (abs_nonneg _) (le_trans (abs_nonneg _) hv)
  have hx : |a^2-q^2| ≤ (2*s+1)*v := by
    rw [show a^2-q^2=(a-q)*(a+q) by ring,abs_mul]
    simpa only [mul_comm] using hp
  have hx' := abs_le.mp hx
  apply abs_le.mpr
  constructor <;> linarith only [hu0,hu,hx'.1,hx'.2]

end Erdos552

#print axioms Erdos552.near_bipartite_integer_point
#print axioms Erdos552.near_bipartite_lattice_round
#print axioms Erdos552.near_bipartite_group_round
#print axioms Erdos552.near_bipartite_variance_cancel
#print axioms Erdos552.near_bipartite_centered_energy
#print axioms Erdos552.near_bipartite_square_distance
