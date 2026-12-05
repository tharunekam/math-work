import QuadraticFormGrade
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Erdos132.QuadraticDyadic

/-- An integral vertical weight congruent to one modulo four preserves the
2-adic valuation of the unweighted squared displacement. -/
theorem weighted_grade (c a b : ℤ) (na : a^2+(4*c+1)*b^2≠0) (nb : a^2+b^2≠0) :
    padicValInt 2 (a^2+(4*c+1)*b^2)=padicValInt 2 (a^2+b^2) := by
  apply QuadraticFormGrade.weighted_grade_for (padicValInt 2) _ _ c a b na nb
  · intro z odd
    apply padicValInt.eq_zero_of_not_dvd
    rintro ⟨k,hk⟩
    omega
  · intro z nz
    exact padicValInt_mul_eq_succ (p:=2) z nz

end Erdos132.QuadraticDyadic

#print axioms Erdos132.QuadraticDyadic.weighted_grade
