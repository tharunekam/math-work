module
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace A401119.MersenneDetRoots
open Polynomial
variable {K : Type*} [Field K] [Fintype K]

/-- The monic determinant obtained from the Dickson matrix is forced by its
nonzero eigenvalue parameters once its degree is the size of the unit group. -/
theorem polynomial_on_units (p : K[X]) (hp : IsMonicOfDegree p (Fintype.card K - 1))
    (hzero : ∀ u : Kˣ, p.eval (u:K)=0) :
    p=X^(Fintype.card K-1)-1 := by
  classical
  have hp0 : 0 < Fintype.card K-1 := by
    have := Fintype.one_lt_card (α:=K)
    omega
  have htarget : IsMonicOfDegree ((X : K[X])^(Fintype.card K-1)-1) (Fintype.card K-1) :=
    (isMonicOfDegree_X_pow K _).sub (by simpa using hp0)
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=fun u : Kˣ => (u:K)) Units.val_injective
  · intro u
    simp [hzero u,FiniteField.pow_card_sub_one_eq_one (u:K) u.ne_zero]
  · rw [Fintype.card_units]
    exact IsMonicOfDegree.natDegree_sub_lt hp0.ne' hp htarget

#print axioms polynomial_on_units
end A401119.MersenneDetRoots
