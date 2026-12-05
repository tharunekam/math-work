import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

namespace Erdos132.RegularCyclotomicCosine

open Polynomial

noncomputable def theta (n e : ℕ) : ℝ := (e:ℝ)*Real.pi/(n:ℝ)

noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (((Real.pi/(n:ℝ):ℝ):ℂ)*Complex.I)

theorem zeta_primitive {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (zeta n) (2*n) := by
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have same : zeta n = Complex.exp (2*(Real.pi:ℂ)*Complex.I/((2*n:ℕ):ℂ)) := by
    unfold zeta
    congr 1
    push_cast
    field_simp [hnC] <;> ring
  rw [same]
  exact Complex.isPrimitiveRoot_exp (2*n) (by omega)

theorem zeta_eq_exp (n : ℕ) : zeta n = Complex.exp ((Real.pi:ℂ)*Complex.I/(n:ℂ)) := by
  unfold zeta
  congr 1
  push_cast
  ring

theorem zeta_pow (n e : ℕ) : zeta n^e = Complex.exp (((theta n e : ℝ):ℂ)*Complex.I) := by
  unfold zeta theta
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem theta_reflect {n e : ℕ} (hn : 0 < n) (he : e ≤ 2*n) :
    theta n (2*n-e) = 2*Real.pi-theta n e := by
  unfold theta
  rw [Nat.cast_sub he]
  push_cast
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hnR] <;> ring

/-- The real doubled cosine is an integral coefficient in the chosen
2n-th root. The exponent 2n-e includes both endpoint cases. -/
theorem twice_cos {n e : ℕ} (hn : 0 < n) (he : e ≤ 2*n) :
    ((2*Real.cos (theta n e) : ℝ):ℂ) = zeta n^e + zeta n^(2*n-e) := by
  rw [zeta_pow,zeta_pow,theta_reflect hn he]
  apply Complex.ext
  · simp only [Complex.ofReal_re,Complex.add_re,Complex.exp_ofReal_mul_I_re,Real.cos_two_pi_sub]
    ring
  · simp only [Complex.ofReal_im,Complex.add_im,Complex.exp_ofReal_mul_I_im,Real.sin_two_pi_sub]
    ring

/-- Polynomial in the primitive root whose evaluation is twice the cosine. -/
noncomputable def coefficient (n e : ℕ) : Polynomial ℤ := X^e+X^(2*n-e)

noncomputable def atRoot (n : ℕ) : Polynomial ℤ →+* ℂ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℂ) (zeta n)

theorem evaluate_coefficient {n e : ℕ} (hn : 0 < n) (he : e ≤ 2*n) :
    atRoot n (coefficient n e) = ((2*Real.cos (theta n e) : ℝ):ℂ) := by
  rw [twice_cos hn he]
  simp [atRoot,coefficient]

/-- As a polynomial in the radius ratio, the normalized cross row has
quadratic coefficient 1 and linear coefficient minus the doubled cosine. -/
noncomputable def radialPolynomial (n e : ℕ) : Polynomial (Polynomial ℤ) :=
  X^2-C (coefficient n e)*X+1

theorem evaluate_radial_polynomial (n e : ℕ) (t : ℂ) :
    Polynomial.eval₂ (atRoot n) t (radialPolynomial n e) =
      t^2-(atRoot n (coefficient n e))*t+1 := by
  simp [radialPolynomial]

end Erdos132.RegularCyclotomicCosine

#print axioms Erdos132.RegularCyclotomicCosine.zeta_primitive
#print axioms Erdos132.RegularCyclotomicCosine.zeta_eq_exp
#print axioms Erdos132.RegularCyclotomicCosine.zeta_pow
#print axioms Erdos132.RegularCyclotomicCosine.twice_cos
#print axioms Erdos132.RegularCyclotomicCosine.evaluate_coefficient
#print axioms Erdos132.RegularCyclotomicCosine.evaluate_radial_polynomial
