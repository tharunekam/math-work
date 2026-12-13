import Mathlib

namespace Erdos552

open scoped BigOperators

/-- The integer degree jump consumes a squared centered-neighborhood budget. -/
theorem even_offset_high_penalty (j u alpha e tau delta : ℝ)
    (hj : 0 ≤ j) (hu : u ≤ 2*j+1) (hd : 0 ≤ delta)
    (hc : u ≤ j ∨ j+1 ≤ u)
    (hrow : u+alpha+e ≤ 2*j+3/2+tau)
    (hdelta : alpha = j+1/2+tau+delta) :
    delta^2*(u-j) ≤ (j+1)*e^2 := by
  rcases hc with h | h
  · have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg delta) (sub_nonpos.mpr h)
    have h2 := mul_nonneg (show 0 ≤ j+1 by linarith) (sq_nonneg e)
    linarith
  · have he : e ≤ -delta := by linarith
    have he2 : delta^2 ≤ e^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ -e-delta by linarith)
        (show 0 ≤ -e+delta by linarith)]
    calc
      delta^2*(u-j) ≤ delta^2*(j+1) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg delta)
      _ = (j+1)*delta^2 := by ring
      _ ≤ (j+1)*e^2 := mul_le_mul_of_nonneg_left he2 (by linarith)

theorem even_offset_mean_gap (j alpha : ℝ)
    (h : alpha ≤ j+1/2) : 1/2 ≤ 2*j+3/2-2*alpha := by linarith

/-- Positive trace mass cannot be supported without a negative first moment. -/
theorem even_offset_zero_positive (T p : ℝ) (hT : 0 < T)
    (hp : 0 ≤ p) (h : T*p ≤ 0) : p=0 := by
  by_contra hn
  have hpp : 0 < p := lt_of_le_of_ne hp (Ne.symm hn)
  exact (not_lt_of_ge h) (mul_pos hT hpp)

theorem even_offset_mirror (t T p sigma : ℝ)
    (ht : 0 < t) (hT : t < T)
    (h : t^2+(T^2-t^2)*p ≤ sigma) :
    (t*T-sigma)/(T-t) ≤ t-(t+T)*p := by
  have hden : 0 < T-t := sub_pos.mpr hT
  apply (div_le_iff₀ hden).2
  nlinarith only [h]

/-- Exact polynomial expansion with no restrictions on the traces. -/
theorem even_offset_general_quartic (t s B C d x : ℝ) :
    (x^2-t*x+B-d)*(x^2-s*x+C-d) =
      (d-x^2)^2+(t+s)*x*(d-x^2)-(B+C+t*s)*(d-x^2)
      -(t*C+s*B)*x+t*s*d+B*C := by
  ring

/-- Individual weight contribution in the nonuniform Perron correction to tr(AQ²). -/
theorem even_offset_perron_correction (N d lam mu w : ℝ) :
    2*N*w*(mu*(d-mu^2)-lam*(d-lam^2))+N^2*w*(mu-lam) =
      N*w*(lam-mu)*(2*(lam^2+lam*mu+mu^2-d)-N) := by
  ring

/-- Normalized graph edge gap, after the row-diagonal restriction. -/
theorem even_offset_negative_gap (T B C sigma alpha v : ℝ) (hT : T ≠ 0) :
    (2-B-C)*(sigma-2*alpha)/T
      -2*(alpha*(sigma-2*alpha)-v)/T-T*(1-alpha)+T*B
      -((sigma-2*alpha)^2-T*(sigma-2*alpha)+v) =
    T*(sigma-alpha-1+B)-(sigma-2*alpha)^2
      +(2-B-C-2*alpha)*(sigma-2*alpha)/T+(2/T-1)*v := by
  field_simp [hT]
  <;> ring

theorem even_offset_shifted_chord (T x : ℝ) (hT : T ≠ 0) :
    T*(9/8-x/2)-(3/2-2*x)^2-2*x*(3/2-2*x)/T
      +(2/T-1)*x*(1-x) =
    (1-2*x)*(9*(T-2)/8)+2*x*((7*T-4)/8)
      +(3-2/T)*x*(1/2-x) := by
  field_simp [hT]
  <;> ring

theorem even_offset_chord_lower (T x : ℝ) (hT : 2 ≤ T)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    min (9*(T-2)/8) ((7*T-4)/8) ≤
      (1-2*x)*(9*(T-2)/8)+2*x*((7*T-4)/8)
        +(3-2/T)*x*(1/2-x) := by
  have hden : 0 < T := by linarith
  have hdiv : 2/T ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (min_le_left (9*(T-2)/8) ((7*T-4)/8))
    (show 0 ≤ 1-2*x by linarith)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right (9*(T-2)/8) ((7*T-4)/8))
    (show 0 ≤ 2*x by linarith)
  have h3 := mul_nonneg (mul_nonneg (show 0 ≤ 3-2/T by linarith) hx)
    (show 0 ≤ 1/2-x by linarith)
  nlinarith only [h1,h2,h3]

theorem even_offset_shift_monotone (T tau ell : ℝ)
    (hT : 2 ≤ T) (htau : tau ≤ 3/2) (hell : 1 ≤ ell) :
    0 ≤ (ell-1)*(T-2*tau/T) := by
  have hden : 0 < T := by linarith
  have hsq : 4 ≤ T*T := by nlinarith [mul_nonneg (show 0 ≤ T-2 by linarith) (show 0 ≤ T+2 by linarith)]
  have hfrac : 2*tau/T ≤ T := (div_le_iff₀ hden).2 (by linarith)
  exact mul_nonneg (by linarith) (by linarith)

end Erdos552

#print axioms Erdos552.even_offset_high_penalty
#print axioms Erdos552.even_offset_mean_gap
#print axioms Erdos552.even_offset_zero_positive
#print axioms Erdos552.even_offset_mirror
#print axioms Erdos552.even_offset_general_quartic
#print axioms Erdos552.even_offset_perron_correction
#print axioms Erdos552.even_offset_negative_gap
#print axioms Erdos552.even_offset_shifted_chord
#print axioms Erdos552.even_offset_chord_lower
#print axioms Erdos552.even_offset_shift_monotone
