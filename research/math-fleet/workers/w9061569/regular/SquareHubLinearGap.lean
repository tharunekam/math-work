import Mathlib

namespace Erdos552

theorem square_hub_exceptional_incidence (D t p e : ℤ)
    (hD : 0 ≤ D) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hcap : e^2 ≤ t*(e+p^2)) (htsmall : 1600*t ≤ 9*D^2) :
    40*e ≤ 40*t+3*D*p := by
  by_contra! h
  have h1 : 0 < 40*(e-t)-3*D*p := by linarith
  have h2 : 0 ≤ 3*D*p := by positivity
  have h3 : 0 < 40*(e-t)+3*D*p := by linarith
  have h4 := mul_pos h1 h3
  have h5 := mul_nonneg (show 0 ≤ 9*D^2-1600*t by linarith) (sq_nonneg p)
  have h6 : 0 ≤ e-t := by linarith
  have h7 := mul_nonneg ht h6
  nlinarith only [h4,h5,h7,hcap]

theorem square_hub_linear_budget (D m delta B : ℤ)
    (hD : 10000 ≤ D) (hm : 50*m ≤ 101*D)
    (hd : 0 ≤ delta) (hdD : delta ≤ 2*D) (hB : 0 ≤ B)
    (hledger : B = m*(D+3)-2*D^2-(3*D+4)*delta+delta^2) :
    1000*B ≤ 21*D^2 ∧ 1000*delta ≤ 21*D := by
  have h0 := mul_nonneg (show 0 ≤ 2*D-delta by omega) hd
  have h1 := mul_nonneg (show 0 ≤ D+3 by omega) (show 0 ≤ 101*D-50*m by omega)
  have h2 := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ D-6060 by omega)
  have h3 : 1000*(m*(D+3)-2*D^2) ≤ 21*D^2 := by nlinarith only [h1,h2]
  have h4 := mul_nonneg (show 0 ≤ D+4 by omega) hd
  constructor
  · nlinarith only [h0,h3,h4,hledger]
  · by_contra! hh
    have h5 := mul_pos (show 0 < D by omega) (show 0 < 1000*delta-21*D by omega)
    nlinarith only [h0,h3,h5,hledger,hB,hd]

theorem square_hub_linear_hub_bound (D p : ℤ) (hD : 0 < D) (hp : 0 ≤ p)
    (hcap : 1000*(D+2)*p ≤ 3041*D^2+150*D*p) :
    5*p ≤ 18*D := by
  by_contra! h
  have h1 := mul_pos hD (show 0 < 5*p-18*D by omega)
  nlinarith only [hcap,h1,hp,sq_nonneg D]

theorem square_hub_linear_lower (D m B delta p W : ℤ) (hD : 10000 ≤ D)
    (hm : 50*m ≤ 101*D) (hB : 1000*B ≤ 21*D^2)
    (hd : 0 ≤ delta) (hdD : 1000*delta ≤ 21*D) (hp : 5*p ≤ 18*D)
    (hW : D^2-m-B-(delta+4)*p ≤ W) :
    9*D^2 ≤ 10*W := by
  have h1 := mul_nonneg (show 0 ≤ 18*D-5*p by omega) (show 0 ≤ delta+4 by omega)
  have h2 := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ 21*D-1000*delta by omega)
  have h3 := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ D-10000 by omega)
  nlinarith only [hm,hB,h1,h2,h3,hW]

theorem square_hub_linear_norm (D m B Z : ℤ) (hD : 10000 ≤ D)
    (hm : 50*m ≤ 101*D) (hB : 1000*B ≤ 21*D^2)
    (hZ : Z ≤ 2*B+3*m) : 1000*Z ≤ 43*D^2 := by
  have h1 := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ D-6060 by omega)
  nlinarith only [hm,hB,hZ,h1]

theorem square_hub_linear_gap (D p W : ℤ)
    (hD : 0 < D) (hp : 0 ≤ p) (hpD : 5*p ≤ 18*D)
    (hL : 9*D^2 ≤ 10*W) (hU : 1000*W^2 ≤ 43*D^2*p*(D+p)) :
    False := by
  have h1 := mul_nonneg (show 0 ≤ 18*D-5*p by omega)
    (show 0 ≤ 23*D+5*p by omega)
  have h2 := mul_nonneg (sq_nonneg D)
    (show 0 ≤ 414*D^2-25*p*(D+p) by nlinarith only [h1])
  have h3 := mul_nonneg (show 0 ≤ 10*W-9*D^2 by linarith)
    (show 0 ≤ 10*W+9*D^2 by nlinarith only [hL,sq_nonneg D])
  have h4 : 0 < D^4 := by positivity
  nlinarith only [h2,h3,hU,h4]

end Erdos552

#print axioms Erdos552.square_hub_exceptional_incidence
#print axioms Erdos552.square_hub_linear_budget
#print axioms Erdos552.square_hub_linear_hub_bound
#print axioms Erdos552.square_hub_linear_lower
#print axioms Erdos552.square_hub_linear_norm
#print axioms Erdos552.square_hub_linear_gap
