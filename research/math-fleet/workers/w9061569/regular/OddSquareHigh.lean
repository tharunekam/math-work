import Mathlib

namespace Erdos552

theorem odd_high_cut_identity (D a N h j E F L S : ℤ)
    (hd : D = 2*a+1) (hn : N = D^2) (hh : h = D*a-j)
    (hs : S = (D+1)*h+E)
    (hf : F+L = h*(h-1)-2*a*S+N*a*(a+1)) :
    (D-1)*E+F+L = j*(D+j) := by
  calc
    (D-1)*E+F+L = (D-1)*E+(F+L) := by ring
    _ = _ := by rw [hf, hs, hh, hn, hd]; ring

theorem odd_high_card_cap (D E B : ℤ)
    (hd : 1 < D) (he : 0 ≤ E) (hb : 0 ≤ B)
    (h : (D-1)*E+B = 1-D) : False := by
  have hp := mul_nonneg (show 0 ≤ D-1 by omega) he
  linarith

theorem odd_high_surplus_cap (D j E B : ℤ)
    (hj : 0 ≤ j) (hd : j*(j+1)+1 < D)
    (hb : 0 ≤ B) (h : (D-1)*E+B = j*(D+j)) :
    E ≤ j := by
  have hd1 : 0 ≤ D-1 := by nlinarith [mul_nonneg hj (show 0 ≤ j+1 by omega)]
  by_contra! hc
  have hp := mul_nonneg hd1 (show 0 ≤ E-j-1 by omega)
  nlinarith only [hp, hb, h, hd]

theorem odd_middle_card_cap (D m U : ℤ)
    (hd : 1 < D) (hm : 0 ≤ m) (hu : 2*U = D*(D+1))
    (hc : (m*D)^2 ≤ U*m*(D+m-1)) : m ≤ D+1 := by
  by_contra! h
  have hp : 0 < D*m*(D-1)*(m-D-1) :=
    mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have he : D*m*(D-1)*(m-D-1) =
      2*((m*D)^2-U*m*(D+m-1)) := by
    calc
      _ = 2*(m*D)^2-(D*(D+1))*m*(D+m-1) := by ring
      _ = _ := by rw [← hu]; ring
  linarith

theorem odd_middle_boundary (D m delta : ℤ)
    (hc : m ≤ D+1) (hd : 0 ≤ delta) (hp : delta % 2 = 1)
    (h : delta ≤ m-D) : m = D+1 ∧ delta = 1 := by omega

theorem odd_deficit_cost (a t r : ℤ) (hr : r = max (a-t) 0) :
    r*(r+1) ≤ (t-a)*(t-a-1) := by
  by_cases h : a ≤ t
  · rw [hr, max_eq_right (by omega : a-t ≤ 0)]
    by_cases h' : t = a
    · simp [h']
    · have hp := mul_nonneg (show 0 ≤ t-a by omega) (show 0 ≤ t-a-1 by omega)
      linarith
  · rw [hr, max_eq_left (by omega : 0 ≤ a-t)]
    ring_nf
    exact le_refl _

theorem odd_deficit_pair_lower (j r s : ℤ)
    (hr : 1 ≤ r) (hj : r ≤ j-1) (hs : j ≤ s) :
    j-1 ≤ r*(s-r) := by
  have h1 := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ s-j by omega)
  have h2 := mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ j-r-1 by omega)
  nlinarith only [h1,h2]

theorem odd_single_deficit_exclusion (D j m : ℤ)
    (hd : 2*j+1 < D) (hm : D+j+1 ≤ m)
    (hc : 2*m ≤ D+3+4*j) : False := by omega

theorem odd_distributed_deficit_exclusion (D j m : ℤ)
    (hj : 2 ≤ j) (hd : j^3 < D) (hm : D+j+1 ≤ m)
    (hc : 8*m*(j-1) ≤ j^2*(j+1)^2) : False := by
  have hpoly : (j+1)^2 ≤ 8*j*(j-1) := by
    have hp := mul_nonneg (show 0 ≤ j-2 by omega) (show 0 ≤ 7*j+4 by omega)
    nlinarith only [hp]
  have h1 := mul_le_mul_of_nonneg_left hpoly (sq_nonneg j)
  have hp : 0 < 8*(m-j^3)*(j-1) :=
    mul_pos (mul_pos (by norm_num) (by omega)) (by omega)
  nlinarith only [h1,hp,hc]

theorem odd_local_cap (D k b t : ℤ)
    (h : (D-k-1)*(D+b)+(k+1)*t ≤ D^2-1) :
    (k+1)*t ≤ (k+1-b)*D+b*(k+1)-1 := by nlinarith only [h]

end Erdos552

#print axioms Erdos552.odd_high_cut_identity
#print axioms Erdos552.odd_high_card_cap
#print axioms Erdos552.odd_high_surplus_cap
#print axioms Erdos552.odd_middle_card_cap
#print axioms Erdos552.odd_middle_boundary
#print axioms Erdos552.odd_deficit_cost
#print axioms Erdos552.odd_deficit_pair_lower
#print axioms Erdos552.odd_single_deficit_exclusion
#print axioms Erdos552.odd_distributed_deficit_exclusion
#print axioms Erdos552.odd_local_cap
