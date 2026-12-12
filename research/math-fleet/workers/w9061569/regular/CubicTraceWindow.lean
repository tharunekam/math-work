import Mathlib

namespace Erdos552

theorem cubic_window_positive_q (m Q V a b : ℝ)
    (hm : 20 ≤ m) (hV : V < Q)
    (hQ : Q = 3*m^2+a-b)
    (ha : 2*(m+2)*a ≤ V+3*(m+2)^2)
    (hb : -2*(m+2)*b ≤ Q+3*(m+2)^2) :
    Q < 3*(m+2)^2 := by
  have he : 2*(m+2)*(Q-3*m^2) = 2*(m+2)*a-2*(m+2)*b := by rw [hQ]; ring
  have hbound : 2*(m+1)*Q < 6*(m+2)*m^2+6*(m+2)^2 := by linarith only [ha,hb,he,hV]
  by_contra! h
  have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(m+1) by linarith)
  have hpos : 0 < 12*m*(m+2) := by positivity
  linarith only [hbound,hp,hpos]

theorem cubic_window_positive_q_roots (m x y z : ℝ)
    (hm : 20 ≤ m)
    (hV : (x^2+x-m^2)^2+(y^2+y-m^2)^2+(z^2+z-m^2)^2 < x^2+y^2+z^2) :
    x^2+y^2+z^2 < 3*(m+2)^2 := by
  let u := x^2+x-m^2
  let v := y^2+y-m^2
  let w := z^2+z-m^2
  apply cubic_window_positive_q m (x^2+y^2+z^2) (u^2+v^2+w^2) (u+v+w) (x+y+z) hm hV
  · dsimp [u,v,w]; ring
  · nlinarith only [sq_nonneg (u-(m+2)),sq_nonneg (v-(m+2)),sq_nonneg (w-(m+2))]
  · nlinarith only [sq_nonneg (x+(m+2)),sq_nonneg (y+(m+2)),sq_nonneg (z+(m+2))]

theorem cubic_window_close (a m : ℝ) (ha : 0 ≤ a) (hm : 20 ≤ m)
    (h : |a^2-m^2| < 2*m+1/4) :
    |a-m| < 2 := by
  rw [abs_lt] at h ⊢
  constructor
  · by_contra! hh
    have h1 := mul_nonneg (show 0 ≤ m-2-a by linarith) (show 0 ≤ m-2+a by linarith)
    nlinarith
  · by_contra! hh
    have h1 := mul_nonneg (show 0 ≤ a-m-2 by linarith) (show 0 ≤ a+m+2 by linarith)
    nlinarith

theorem cubic_window_gap (a q : ℤ)
    (h : |(a:ℝ)-(q:ℝ)+3/2| < 2) :
    a=q-3 ∨ a=q-2 ∨ a=q-1 ∨ a=q := by
  rw [abs_lt] at h
  have h1 : (-4:ℝ) < (a:ℝ)-(q:ℝ) := by linarith [h.1]
  have h2 : (a:ℝ)-(q:ℝ) < 1 := by linarith [h.2]
  have h3 : -4 < a-q := by exact_mod_cast h1
  have h4 : a-q < 1 := by exact_mod_cast h2
  omega

theorem cubic_window_outer_gap (a q : ℤ)
    (h1 : a ≠ q-2) (h2 : a ≠ q-1) :
    (3/2:ℝ) ≤ |(a:ℝ)-(q:ℝ)+3/2| := by
  have h : a-q ≤ -3 ∨ 0 ≤ a-q := by omega
  rcases h with h | h
  · have hh : (a:ℝ)-(q:ℝ) ≤ -3 := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : 0 ≤ (a:ℝ)-(q:ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem cubic_window_outer_deficit (m Q V : ℝ) (hm : 20 ≤ m)
    (hQ : Q ≤ 3*(m+2)^2) (hV : (3*m-4)^2 ≤ 3*V) :
    Q-V ≤ 21*m := by nlinarith

theorem cubic_window_sharp_ledger (m : ℝ) :
    (3*m^4-4*m^3/3+10*m^2/3+32*m/9-3)
      +2*(m^3-3*m^2+m/3+2)
      +(1-2*m^2)*(3*m^2-2*m/3+1)
      -2*m^2*(m-1)+3*m^4 = m^2/3+32*m/9+2 := by ring

theorem cubic_window_finite_packing (N I O : ℝ)
    (hN : 0 ≤ N) (hI : 0 ≤ I) (hO : 0 ≤ O)
    (hcount : I+O ≤ N)
    (h : N/5 ≤ I+(7/100 : ℝ)*O) :
    13*N ≤ 93*I := by linarith

end Erdos552

#print axioms Erdos552.cubic_window_positive_q
#print axioms Erdos552.cubic_window_positive_q_roots
#print axioms Erdos552.cubic_window_close
#print axioms Erdos552.cubic_window_gap
#print axioms Erdos552.cubic_window_outer_gap
#print axioms Erdos552.cubic_window_outer_deficit
#print axioms Erdos552.cubic_window_sharp_ledger
#print axioms Erdos552.cubic_window_finite_packing
