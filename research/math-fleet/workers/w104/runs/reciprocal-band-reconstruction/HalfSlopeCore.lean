import Mathlib

/-! Arithmetic helpers for HALF-SLOPE.md. Research only; uncompiled. -/
namespace MathFleet.W104.HalfSlope

theorem sum_identity (q S P C E z m u : ℤ)
    (hS : S = q^2-q+1)
    (hC : C = P-4*z) (hE : E = 2*z-P)
    (hm : q*C+E = 2*m*S) (hu : E = 2*m-2*u*q)
    (hq : q ≠ 0) :
    2*S*(u+m) = (2*q-1)*P-6*q*z := by
  have he : q*(2*S*(u+m)-((2*q-1)*P-6*q*z)) = 0 := by
    rw [hC, hE] at hm
    rw [hE] at hu
    linear_combination -(q+1)*hm + S*hu + (P-2*z)*hS
  rcases mul_eq_zero.mp he with h | h
  · exact False.elim (hq h)
  · exact sub_eq_zero.mp h

theorem norm_quadratic_bound (A a : ℤ)
    (hA : 4 ≤ A) (ha : 1 ≤ a) (ha' : a < A) :
    A^2-5*A*a+8*a^2 ≤ 4*A^2-11*A+8 := by
  have h1 : 0 ≤ A-1-a := by omega
  have h2 : 0 ≤ 3*A+8*a-8 := by omega
  nlinarith [mul_nonneg h1 h2]

theorem correction_numerator (q A : ℤ) (hq : 4 ≤ q) :
    q*(q+3)*A^2 ≤ 4*(q^2-q+1)*A^2 := by
  have hp : 0 ≤ 3*q^2-7*q+4 := by nlinarith [mul_nonneg (show 0 ≤ q-4 by omega) (show 0 ≤ q by omega)]
  nlinarith [mul_nonneg hp (sq_nonneg A)]

theorem norm_rearrangement (N t a D q J S : ℤ)
    (h : N*t=a*D-a*(D+2*a)*q+J*S) :
    S*(J+a*D)=N*t+a*D*S+a*(D+2*a)*q-a*D := by
  linear_combination -h

end MathFleet.W104.HalfSlope
