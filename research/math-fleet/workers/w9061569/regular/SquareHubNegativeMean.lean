import Mathlib

namespace Erdos552

theorem square_hub_negative_budget (D w B B0 : ℤ)
    (hD : 10000 ≤ D) (hw : 0 ≤ w) (hwD : 1000*w ≤ D)
    (hB0 : 1000*B0 ≤ 21*D^2)
    (hledger : B = B0+(3*D+4)*w+w^2) : 40*B ≤ D^2 := by
  have h1 := mul_nonneg (show 0 ≤ D-1000*w by omega) hw
  have h2 := mul_nonneg (show 0 ≤ D-1000*w by omega) (show 0 ≤ D by omega)
  have h3 := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ D-10000 by omega)
  nlinarith only [hB0,hledger,h1,h2,h3,hwD]

theorem square_hub_negative_exceptional (D t p e : ℤ)
    (hD : 0 ≤ D) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (hcap : e^2 ≤ t*(e+p^2)) (htsmall : 625*t ≤ 4*D^2) :
    25*e ≤ 25*t+2*D*p := by
  by_contra! h
  have h1 : 0 < 25*(e-t)-2*D*p := by linarith
  have h2 : 0 ≤ 2*D*p := by positivity
  have h3 : 0 < 25*(e-t)+2*D*p := by linarith
  have h4 := mul_pos h1 h3
  have h5 := mul_nonneg (show 0 ≤ 4*D^2-625*t by linarith) (sq_nonneg p)
  have h6 : 0 ≤ e-t := by linarith
  have h7 := mul_nonneg ht h6
  nlinarith only [h4,h5,h7,hcap]

theorem square_hub_negative_hub_bound (D p : ℤ) (hD : 0 < D) (hp : 0 ≤ p)
    (hcap : 1000*(D+2)*p ≤ 3047*D^2+160*D*p) :
    10*p ≤ 37*D := by
  by_contra! h
  have h1 := mul_pos hD (show 0 < 10*p-37*D by omega)
  nlinarith only [hcap,h1,hp,sq_nonneg D]

theorem square_hub_negative_lower (D m w B p W : ℤ) (hD : 10000 ≤ D)
    (hm : 50*m ≤ 101*D) (hw : 1000*w ≤ D)
    (hB : 40*B ≤ D^2) (hp : 10*p ≤ 37*D)
    (hW : D^2-m-w-B-4*p ≤ W) : 97*D^2 ≤ 100*W := by
  have h1 := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ D-10000 by omega)
  nlinarith only [hm,hw,hB,hp,hW,h1]

theorem square_hub_negative_norm (D m w B Z : ℤ) (hD : 10000 ≤ D)
    (hm : 50*m ≤ 101*D) (hw : 1000*w ≤ D)
    (hB : 40*B ≤ D^2)
    (hZ : Z ≤ 2*B+3*m+(D+2)*w) : 1000*Z ≤ 52*D^2 := by
  have h1 := mul_nonneg (show 0 ≤ D-1000*w by omega) (show 0 ≤ D+2 by omega)
  have h2 := mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ D-6062 by omega)
  nlinarith only [hm,hB,hZ,h1,h2]

theorem square_hub_negative_gap (D p W : ℤ) (hD : 0 < D) (hp : 0 ≤ p)
    (hpD : 10*p ≤ 37*D) (hL : 97*D^2 ≤ 100*W)
    (hU : 1000*W^2 ≤ 52*D^2*p*(D+p)) : False := by
  have h1 := mul_nonneg (show 0 ≤ 37*D-10*p by omega)
    (show 0 ≤ 47*D+10*p by omega)
  have h2 := mul_nonneg (sq_nonneg D)
    (show 0 ≤ 1739*D^2-100*p*(D+p) by nlinarith only [h1])
  have h3 := mul_nonneg (show 0 ≤ 100*W-97*D^2 by linarith)
    (show 0 ≤ 100*W+97*D^2 by nlinarith only [hL,sq_nonneg D])
  have h4 : 0 < D^4 := by positivity
  nlinarith only [h2,h3,hU,h4]

end Erdos552

#print axioms Erdos552.square_hub_negative_budget
#print axioms Erdos552.square_hub_negative_exceptional
#print axioms Erdos552.square_hub_negative_hub_bound
#print axioms Erdos552.square_hub_negative_lower
#print axioms Erdos552.square_hub_negative_norm
#print axioms Erdos552.square_hub_negative_gap
