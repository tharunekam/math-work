import Mathlib

namespace Erdos552

theorem three_class_expand (D r h l m N delta R Q Ahi Alo Amid U Ehm Emm Ehh Ecc Ehc Ecm : ℤ)
    (hn : N = h + l + m) (hd : delta = h-l)
    (hs : Ahi + Alo + Amid = D*delta+h+l)
    (hh : h*r-Ahi = 2*Ehh+Ehc+Ehm)
    (hl : l*(2*D-2+r)-Alo = 2*Ecc+Ehc+Ecm)
    (hm : m*(D-1+r)-Amid = 2*Emm+Ehm+Ecm)
    (hu : U = delta^2 + D*h+(D-2)*l + 2*Ehc-2*Ehh-2*Ecc)
    (hr : R = U-4*Alo-2*Amid+4*l+m)
    (hq : Q = 4*Ehm+2*Emm+8*Ehh) :
    R+Q = delta^2+(r-2*D)*delta+2*h*r-3*h+l+m*(D+r) := by
  linear_combination hr + hq + hu - 3*hh + hl - hm - 3*hs - (D+r)*hd

theorem three_class_centered (D m delta R Q : ℤ)
    (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hledger : R+Q = delta^2-(2*D+2)*delta-D^2+m*(D+1))
    (hc : ((D+1)*delta-m)^2 ≤ D^2*R) :
    2*(D+1)*delta*(D^2-m)+(2*D+1)*delta^2+m^2
      ≤ D^2*(m*(D+1)-D^2) := by
  have h := mul_nonneg (sq_nonneg D) hQ
  have he : D^2*(m*(D+1)-D^2) -
      (2*(D+1)*delta*(D^2-m)+(2*D+1)*delta^2+m^2) =
      D^2*Q + D^2*R - ((D+1)*delta-m)^2 := by
    linear_combination -D^2*hledger
  linarith

theorem three_class_positive_surplus (D m delta : ℤ)
    (hD : 2 ≤ D) (hd : 1 ≤ delta)
    (hc : 2*(D+1)*delta*(D^2-m)+(2*D+1)*delta^2+m^2
      ≤ D^2*(m*(D+1)-D^2)) : D < m := by
  by_contra! hm
  have hD0 : 0 ≤ D := by omega
  have hD1 : 0 ≤ D-1 := by omega
  have hA : 0 ≤ D^2-D := by nlinarith [mul_nonneg hD0 hD1]
  have hB : 0 ≤ D^2-m := by linarith
  have hC : 0 ≤ 2*(D+1) := by omega
  have h1 : 2*(D+1)*(D^2-D) ≤ 2*(D+1)*(D^2-m) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have h2 : 2*(D+1)*(D^2-m) ≤ 2*(D+1)*delta*(D^2-m) := by
    have hh := mul_nonneg (mul_nonneg hC (show 0 ≤ delta-1 by omega)) hB
    nlinarith only [hh]
  have h3 : D^2*(m*(D+1)-D^2) ≤ D^3 := by
    have hh := mul_nonneg (mul_nonneg (sq_nonneg D) (show 0 ≤ D+1 by omega)) (show 0 ≤ D-m by omega)
    nlinarith only [hh]
  have h4 : D^3 < 2*(D+1)*(D^2-D) := by
    have hp : 0 < D^2-2 := by nlinarith [sq_nonneg (D-2)]
    have hh := mul_pos (show 0 < D by omega) hp
    nlinarith only [hh]
  have h5 := mul_nonneg (show 0 ≤ 2*D+1 by omega) (sq_nonneg delta)
  linarith [sq_nonneg m]

theorem three_class_balanced (D m R Q : ℤ)
    (hD : 0 < D) (hR : m ≤ R) (hQ : 0 ≤ Q)
    (hledger : R+Q = m*(D+1)-D^2) :
    D ≤ m ∧ (m = D → R = m ∧ Q = 0) := by
  constructor
  · by_contra! hm
    have hh := mul_pos hD (show 0 < D-m by omega)
    nlinarith only [hh, hR, hQ, hledger]
  · intro hm
    subst m
    have hh : R+Q = D := by nlinarith only [hledger]
    omega

theorem three_class_integer_residual (a : ℤ) : 0 ≤ a^2+a := by
  by_cases h : 0 ≤ a
  · nlinarith [sq_nonneg a]
  · have ha : a ≤ -1 := by omega
    have hp := mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a-1 by omega)
    nlinarith only [hp]

end Erdos552

#print axioms Erdos552.three_class_expand
#print axioms Erdos552.three_class_centered
#print axioms Erdos552.three_class_positive_surplus
#print axioms Erdos552.three_class_balanced
#print axioms Erdos552.three_class_integer_residual
