import SpectrumIrreducibility
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import Mathlib.Tactic

namespace Erdos132.SpectrumFields
open Polynomial

theorem small_irreducible {p : ℤ[X]} (hm : p.Monic)
    (lo : 2 ≤ p.natDegree) (hi : p.natDegree ≤ 3)
    (nr : ∀ z : ℤ, ¬p.IsRoot z) : Irreducible p := by
  apply (hm.irreducible_iff_roots_eq_zero_of_degree_le_three lo hi).2
  apply Multiset.eq_zero_of_forall_notMem
  intro z hz
  exact nr z ((mem_roots hm.ne_zero).1 hz)

private theorem quadratic_shape {q : ℤ[X]} (hm : q.Monic) (dg : q.natDegree=2) :
    q=X^2+C (q.coeff 1)*X+C (q.coeff 0) := by
  have lead := hm.coeff_natDegree
  rw [dg] at lead
  simpa only [lead,C_1,one_mul] using
    (eq_quadratic_of_degree_le_two (p:=q) (natDegree_le_iff_degree_le.mp dg.le))

private theorem multiply_quadratics (a b c d : ℤ) :
    (X^2+C a*X+C b)*(X^2+C c*X+C d) =
    X^4+C (a+c)*X^3+C (a*c+b+d)*X^2+C (a*d+b*c)*X+C (b*d) := by
  simp only [map_add,map_mul]
  ring

/-- The unit constant coefficient rules out a 2+2 factorization whenever
the linear coefficient differs from both signs of the cubic coefficient. -/
theorem quartic_irreducible {p : ℤ[X]} (hm : p.Monic) (dg : p.natDegree=4)
    (one : p.coeff 0=1) (nr : ∀ t : ℤ, ¬p.IsRoot t)
    (unequal : p.coeff 1≠p.coeff 3 ∧ p.coeff 1≠ -(p.coeff 3)) : Irreducible p := by
  have notOne : p≠1 := by rintro rfl; simp at dg
  apply (hm.irreducible_iff_lt_natDegree_lt notOne).2
  intro q mq bounds divides
  obtain ⟨low,high⟩ := Finset.mem_Ioc.mp bounds
  rw [dg] at high
  by_cases linear : q.natDegree=1
  · rw [mq.eq_X_add_C linear,← sub_neg_eq_add,← C_neg] at divides
    exact nr _ (dvd_iff_isRoot.mp divides)
  · have dq : q.natDegree=2 := by omega
    obtain ⟨h,ph⟩ := divides
    have mh : h.Monic := mq.of_mul_monic_left (ph ▸ hm)
    have degEq := natDegree_mul mq.ne_zero mh.ne_zero
    rw [← ph,dg,dq] at degEq
    have dh : h.natDegree=2 := by omega
    let a := q.coeff 1
    let b := q.coeff 0
    let c := h.coeff 1
    let d := h.coeff 0
    have productEq : p=X^4+C (a+c)*X^3+C (a*c+b+d)*X^2+C (a*d+b*c)*X+C (b*d) := by
      calc
        p=q*h := ph
        _=(X^2+C a*X+C b)*(X^2+C c*X+C d) :=
          congrArg₂ (·*·) (quadratic_shape mq dq) (quadratic_shape mh dh)
        _=_ := multiply_quadratics a b c d
    have c0 := congrArg (fun f : ℤ[X] => f.coeff 0) productEq
    have c1 := congrArg (fun f : ℤ[X] => f.coeff 1) productEq
    have c3 := congrArg (fun f : ℤ[X] => f.coeff 3) productEq
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C] at c0 c1 c3
    norm_num at c0 c1 c3
    have unit : b*d=1 := c0.symm.trans one
    have alternatives := Erdos132.SpectrumIrreducibility.quartic_middle a b c d unit
    rw [c1,c3] at unequal
    exact alternatives.elim unequal.1 unequal.2

theorem rational_irreducible {p : ℤ[X]} (hm : p.Monic) (hi : Irreducible p) :
    Irreducible (p.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi

/-- Distinct reduced rational polynomials have distinct values at every real
root of the chosen irreducible modulus. -/
theorem nonzero_value {f g : ℚ[X]} (θ : ℝ) (root : aeval θ f=0)
    (irr : Irreducible f) (degree : g.natDegree<f.natDegree) (nonzero : g≠0) :
    aeval θ g≠0 := by
  intro z
  exact (not_le_of_gt degree)
    (natDegree_le_of_dvd ((irr.dvd_iff_aeval_eq_zero root).1 z) nonzero)

end Erdos132.SpectrumFields
#print axioms Erdos132.SpectrumFields.small_irreducible
#print axioms Erdos132.SpectrumFields.quartic_irreducible
#print axioms Erdos132.SpectrumFields.nonzero_value
