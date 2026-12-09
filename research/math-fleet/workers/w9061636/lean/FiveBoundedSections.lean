import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic

open Polynomial
namespace BealCM.FiveFibre.FormalPicard
noncomputable section

theorem affine_laurent_coefficient {R : Type*} [CommRing R] (p : R[X]) (n : ℕ) :
    p.toLaurent.coeff (n:ℤ)=p.coeff n := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial j r =>
    rw [Polynomial.toLaurent_C_mul_T,←LaurentPolynomial.single_eq_C_mul_T]
    simp [Polynomial.coeff_monomial,AddMonoidAlgebra.single]

/-- There are no Laurent exponents above m on the reciprocal chart of a
section of O(m), over any coefficient ring, including nilpotent thickenings. -/
theorem reciprocal_above_degree {R : Type*} [CommRing R] (q : R[X]) (m n : ℤ) (h : m<n) :
    (LaurentPolynomial.invert q.toLaurent*LaurentPolynomial.T m).coeff n=0 := by
  classical
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul,hp,hq]
  | monomial j r =>
    have ne : -(j:ℤ)+m≠n := by omega
    rw [Polynomial.toLaurent_C_mul_T,map_mul,LaurentPolynomial.invert_C,LaurentPolynomial.invert_T,
      LaurentPolynomial.mul_T_assoc,←LaurentPolynomial.single_eq_C_mul_T]
    simp [AddMonoidAlgebra.single,ne]

theorem chart_degree_bound {R : Type*} [CommRing R] (p q : R[X]) (m : ℤ)
    (e : p.toLaurent=LaurentPolynomial.invert q.toLaurent*LaurentPolynomial.T m) :
    ∀n:ℕ,m<(n:ℤ) → p.coeff n=0 := by
  intro n hn
  rw [←affine_laurent_coefficient,e]
  exact reciprocal_above_degree q m n hn

/-- For v²=H(x) with transition s=v/x³, a global section of O(m) is
controlled by polynomial coefficients through m on its scalar part and
through m−3 on its ordinate part. This same bound holds over every
infinitesimal base and is independent of the truncation order. -/
theorem double_cover_section_bounds {R : Type*} [CommRing R] (m : ℕ) (A B C D : R[X])
    (h₀ : A.toLaurent=LaurentPolynomial.invert C.toLaurent*LaurentPolynomial.T m)
    (h₁ : B.toLaurent=LaurentPolynomial.invert D.toLaurent*LaurentPolynomial.T ((m:ℤ)-3)) :
    (∀n:ℕ,m<n → A.coeff n=0) ∧ (∀n:ℕ,m<n+3 → B.coeff n=0) := by
  constructor
  · intro n hn
    exact chart_degree_bound A C m h₀ n (by omega)
  · intro n hn
    exact chart_degree_bound B D _ h₁ n (by omega)

theorem section_constant_in_degree_zero {R : Type*} [CommRing R] (A B C D : R[X])
    (h₀ : A.toLaurent=LaurentPolynomial.invert C.toLaurent*LaurentPolynomial.T 0)
    (h₁ : B.toLaurent=LaurentPolynomial.invert D.toLaurent*LaurentPolynomial.T (-3)) :
    A=Polynomial.C (A.coeff 0) ∧ B=0 := by
  obtain ⟨ha,hb⟩ := double_cover_section_bounds 0 A B C D h₀ (by simpa using h₁)
  constructor
  · ext n
    cases n with
    | zero => simp
    | succ n => simpa using ha (n+1) (by omega)
  · ext n
    simpa using hb n (by omega)

#print axioms double_cover_section_bounds
#print axioms section_constant_in_degree_zero
end
end BealCM.FiveFibre.FormalPicard
