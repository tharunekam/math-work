import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

namespace BealCM.Integral
open Polynomial

/-- The integral sextic obtained from the Frey pencil by U=Y u. -/
noncomputable def F (x y : ℤ) : ℤ[X] :=
  C 5 * X ^ 6 - C (12*y) * X ^ 5 - C (10*x^5) * X ^ 3 + C (x^10)

private noncomputable def H (x y : ℤ) : ℤ[X] := X^3 - C (2*y) * X^2 - C (x^5)
private noncomputable def G (y : ℤ) : ℤ[X] := X^2 - C y * X - C (y^2)
private noncomputable def P (x y : ℤ) : ℤ[X] := H x y + C 8 * X^3 + C (4*y) * X^2

private theorem frey_degree (x y : ℤ) : (F x y).natDegree = 6 := by
  unfold F
  compute_degree!

private theorem cubic_degree (x y : ℤ) : (H x y).natDegree = 3 := by
  unfold H
  compute_degree!

private theorem quadratic_degree (y : ℤ) : (G y).natDegree = 2 := by
  unfold G
  compute_degree!

private theorem linear_remainder (x y : ℤ) :
    H x y = C (-(x^5+y^3)) + G y * (X - C y) := by
  unfold H G
  simp only [map_add,map_neg,map_mul,map_pow,map_ofNat]
  ring

private theorem cubic_remainder (x y : ℤ) :
    F x y = C (-4) * (X^4 * G y) + H x y * P x y := by
  unfold F P H G
  simp only [map_add,map_neg,map_mul,map_pow,map_ofNat]
  ring

private theorem derivative_factor (x y : ℤ) :
    (F x y).derivative = C 30 * (X^2 * H x y) := by
  simp only [F,H,derivative_add,derivative_sub,derivative_C_mul_X_pow,derivative_C]
  norm_num [map_mul,map_pow,map_ofNat]
  <;> ring

private theorem resultant_quadratic_cubic (x y : ℤ) :
    resultant (G y) (H x y) 2 3 = (x^5+y^3)^2 := by
  have deg : (X - C y : ℤ[X]).natDegree ≤ 1 := by compute_degree!
  have coeff : (G y).coeff 2 = 1 := by norm_num only [G,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
  rw [linear_remainder, resultant_add_mul_right _ _ _ _ _ (by omega) (quadratic_degree y).le,
    resultant_C_right, coeff]
  ring

private theorem resultant_cubic_sextic (x y : ℤ) :
    resultant (H x y) (F x y) 3 6 = -64 * x^20 * (x^5+y^3)^2 := by
  have deg : (P x y).natDegree ≤ 3 := by unfold P H; compute_degree!
  have zero : (H x y).coeff 0 = -(x^5) := by norm_num only [H,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
  have swap := resultant_comm (H x y) (G y) 3 2
  rw [resultant_quadratic_cubic] at swap
  norm_num at swap
  have product := resultant_mul_right (H x y) ((X : ℤ[X])^4) (G y) 3 (cubic_degree x y).le
  rw [natDegree_X_pow, quadratic_degree, resultant_X_pow_right _ _ _ (cubic_degree x y).le,
    zero, swap] at product
  rw [cubic_remainder, resultant_add_mul_right _ _ _ _ _ (by omega) (cubic_degree x y).le,
    resultant_C_mul_right, product]
  ring

/-- Exact resultant as an identity over the integers, including zero coordinates. -/
theorem resultant_integral_frey (x y : ℤ) :
    resultant (F x y) (F x y).derivative 6 5 =
    -64 * 30^6 * x^40 * (x^5+y^3)^2 := by
  have c0 : (F x y).coeff 0 = x^10 := by norm_num only [F,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
  have swap := resultant_comm (F x y) (H x y) 6 3
  rw [resultant_cubic_sextic] at swap
  norm_num at swap
  have product := resultant_mul_right (F x y) ((X : ℤ[X])^2) (H x y) 6 (frey_degree x y).le
  rw [natDegree_X_pow, cubic_degree, resultant_X_pow_right _ _ _ (frey_degree x y).le,
    c0, swap] at product
  rw [derivative_factor, resultant_C_mul_right, product]
  ring

/-- The global signed Fermat equation replaces the cube-sum factor by Z^{2p}. -/
theorem discr_integral_frey {x y z : ℤ} {p : ℕ} (eqn : x^5+y^3=z^p) :
    (F x y).discr = 2^12 * 3^6 * 5^5 * x^40 * z^(2*p) := by
  have fd := frey_degree x y
  have lead : (F x y).leadingCoeff = 5 := by
    change (F x y).coeff (F x y).natDegree = 5
    rw [fd]
    norm_num only [F,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
  have hd := resultant_deriv (f := F x y)
    (natDegree_pos_iff_degree_pos.mp (by omega : 0 < (F x y).natDegree))
  rw [fd, lead] at hd
  have form := resultant_integral_frey x y
  rw [eqn, ← pow_mul, Nat.mul_comm p 2] at form
  norm_num at hd ⊢
  linarith only [hd,form]

#print axioms resultant_integral_frey
#print axioms discr_integral_frey
end BealCM.Integral
