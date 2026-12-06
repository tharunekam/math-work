import OMAStatements.S_mse_3336724
import Mathlib.Tactic

namespace MathFleet.W864

/-- A proper factorization controls the common divisors of d-1 with a square
dividing N. Applied to N=k^4 this is the cube bound underlying the reduced
Fermat test, including the unbounded non-prime-power cases. -/
theorem common_divisor_cube_bound :
  ∀ (N g d e : ℤ), 0 < g → 1 < d → 1 < e → d*e=N+1 →
    g^2 ∣ N → g ∣ d-1 → g^3 ≤ N := by
  intro N g d e hg hd he hde hsq hdiv
  obtain ⟨m, hm⟩ := hsq
  obtain ⟨u, hu⟩ := hdiv
  have hdu : d=1+g*u := by linarith
  let v := g*m-u*e
  have hev : e-1=g*v := by
    dsimp [v]
    linear_combination hde + hm - e*hu
  have ug : 0 < u := by
    by_contra! neg
    have hprod := mul_nonpos_of_nonneg_of_nonpos hg.le neg
    omega
  have vg : 0 < v := by
    by_contra! neg
    have hprod := mul_nonpos_of_nonneg_of_nonpos hg.le neg
    omega
  have heq : N=g^2*u*v+g*(u+v) := by
    calc
      N = d*e-1 := by omega
      _ = (1+g*u)*(1+g*v)-1 := by rw [hdu, show e=1+g*v by linarith]
      _ = _ := by ring
  have cancel : g*((u+v)-g*(m-u*v))=0 := by linear_combination hm-heq
  have hsum : u+v=g*(m-u*v) :=
    sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left hg.ne')
  have quotient : 1 ≤ m-u*v := by
    by_contra! h
    have hh : g*(m-u*v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg.le (by omega)
    omega
  have hsize : g ≤ u+v := by
    rw [hsum]
    simpa using mul_le_mul_of_nonneg_left quotient hg.le
  have huv : u+v ≤ u*v+1 := by
    nlinarith [mul_nonneg (show 0 ≤ u-1 by omega) (show 0 ≤ v-1 by omega)]
  have h1 := mul_le_mul_of_nonneg_left hsize (sq_nonneg g)
  have h2 := mul_le_mul_of_nonneg_left huv (sq_nonneg g)
  have h3 := mul_le_mul_of_nonneg_left hsize hg.le
  nlinarith only [h1,h2,h3,heq]

end MathFleet.W864
