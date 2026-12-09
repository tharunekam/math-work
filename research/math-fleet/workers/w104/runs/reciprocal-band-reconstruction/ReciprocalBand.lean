import Mathlib

/-! Arithmetic core for the reciprocal-band reconstruction. These declarations
are research lemmas, not registered OMA steps. -/
namespace MathFleet.W104.ReciprocalBand

theorem reconstruct_sum_product (q m u a b A B : ℤ)
    (hE : 2*a*b - (B*a + A*b) = 2*m - 2*u*q)
    (hC : B*a + A*b - 4*a*b = 2*m*(q-1) + 2*u) :
    a*b = q*(u-m)-u ∧ B*a+A*b = 2*q*(2*u-m)-2*(u+m) := by
  constructor <;> nlinarith [hE, hC]

theorem discriminant_identity (a b A B : ℤ) :
    (B*a+A*b)^2 - 4*(A*B)*(a*b) = (B*a-A*b)^2 := by
  ring

theorem conjugate_norm_identity (q a D : ℤ) :
    (2*a*q+D)*(D+2*a-2*a*q) =
      D^2+2*a*D+4*a^2-4*a^2*(q^2-q+1) := by
  ring

theorem exact_norm_quotient (q a D : ℤ) :
    (2*a*q+D)*a*q*(-D*q-2*a)+(D^2+2*a*D+4*a^2)*a*(q-1) =
      -a*(q^2-q+1)*(D^2+2*a*D+4*a^2+2*D*a*q) := by
  ring

theorem norm_positive_form (A a : ℤ) :
    (A-4*a)^2+2*a*(A-4*a)+4*a^2 = (A-3*a)^2+3*a^2 := by
  ring

theorem equal_split_square (a b u q V R x : ℤ)
    (hSum : a+b=6*u*V) (hProd : a*b=2*u*q-u)
    (hQ : q=R*V^2) (hX : 2*x=a-b) :
    x^2=V^2*u*(9*u-2*R)+u := by
  have h1 : 4*x^2 = (a-b)^2 := by rw [← hX]; ring
  have h2 : (a+b)^2 = (6*u*V)^2 := by rw [hSum]
  rw [hQ] at hProd
  nlinarith [h1, h2, hProd]

theorem small_band_values (c u : ℕ)
    (hc2 : 2 ≤ c) (hc6 : c ≤ 6) (hu8 : u % 8 = 1)
    (hl : 2^(c+1) < 9*u) (hu : 3*u < 2^c) :
    (c=2 ∧ u=1) ∨ (c=5 ∧ u=9) ∨ (c=6 ∧ u=17) := by
  interval_cases c <;> norm_num at * <;> omega

theorem pow4_residue (j : ℕ) :
    4^j % 17 = 1 ∨ 4^j % 17 = 4 ∨ 4^j % 17 = 16 ∨ 4^j % 17 = 13 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> norm_num

theorem obstruction17 (j : ℕ) : (25*4^j+1) % 17 ≠ 0 := by
  rw [Nat.add_mod, Nat.mul_mod]
  rcases pow4_residue j with h|h|h|h <;> rw [h] <;> norm_num

end MathFleet.W104.ReciprocalBand
