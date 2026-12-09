import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

open Polynomial

namespace BealCM.FiveFibre

noncomputable section

def branchPolynomial {k : Type*} [Field k] (c : k) : k[X] := X^5-X+C c

abbrev CurveRing {k : Type*} [Field k] (c : k) :=
  QuadraticAlgebra k[X] (branchPolynomial c) 0

theorem branch_degree {k : Type*} [Field k] (c : k) : (branchPolynomial c).natDegree=5 := by
  have small : ((-X+C c):k[X]).natDegree≤1 :=
    (natDegree_add_le _ _).trans (by simp)
  have hl : ((-X+C c):k[X]).natDegree < ((X:k[X])^5).natDegree := by
    simp only [natDegree_X_pow]
    omega
  unfold branchPolynomial
  rw [sub_eq_add_neg,add_assoc,natDegree_add_eq_left_of_natDegree_lt hl]
  simp

/-- The norm can vanish only at zero: its two possible nonzero summands
have even and odd polynomial degree. This proves the domain property of the
actual affine coordinate ring, with no smoothness or divisor assumptions. -/
theorem norm_zero_point {k : Type*} [Field k] (c : k) (s : CurveRing c)
    (hs : QuadraticAlgebra.norm s=0) : s=0 := by
  rw [QuadraticAlgebra.norm_def] at hs
  have he : s.re^2=branchPolynomial c*s.im^2 := by linear_combination hs
  by_cases hi : s.im=0
  · have hr : s.re=0 := by simpa [hi] using he
    exact QuadraticAlgebra.ext hr hi
  have hp : branchPolynomial c≠0 := by
    intro h
    have := branch_degree c
    rw [h] at this
    simp at this
  have dd := congrArg Polynomial.natDegree he
  rw [natDegree_mul hp (pow_ne_zero _ hi),natDegree_pow,natDegree_pow,branch_degree] at dd
  omega

instance curveNoZeroDivisors {k : Type*} [Field k] (c : k) : NoZeroDivisors (CurveRing c) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have h' := congrArg QuadraticAlgebra.norm h
    rw [map_mul,QuadraticAlgebra.norm_zero] at h'
    exact (mul_eq_zero.mp h').imp (norm_zero_point c a) (norm_zero_point c b)

def fibreX {k : Type*} [Field k] (c : k) : CurveRing c := ⟨X,0⟩
def fibreY {k : Type*} [Field k] (c : k) : CurveRing c := ⟨0,1⟩

def constantMap {k : Type*} [Field k] (c : k) : k →+* CurveRing c :=
  (algebraMap k[X] (CurveRing c)).comp Polynomial.C

theorem genuine_curve_equation {k : Type*} [Field k] (c : k) :
    (fibreY c)^2 = (fibreX c)^5-fibreX c+constantMap c c := by
  calc (fibreY c)^2=algebraMap k[X] (CurveRing c) (branchPolynomial c) := by
         change (QuadraticAlgebra.omega : CurveRing c)^2=_
         rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk]
         rfl
       _=_ := by
         change (algebraMap k[X] (CurveRing c)) (X^5-X+C c)=
           (algebraMap k[X] (CurveRing c) X)^5-algebraMap k[X] (CurveRing c) X+
           algebraMap k[X] (CurveRing c) (C c)
         rw [map_add,map_sub,map_pow]

theorem fibreY_ne_constant {k : Type*} [Field k] (c v : k) :
    fibreY c - constantMap c v ≠ 0 := by
  intro he
  have hi := congrArg QuadraticAlgebra.im he
  simp [fibreY,constantMap] at hi

#print axioms norm_zero_point
#print axioms genuine_curve_equation
#print axioms fibreY_ne_constant
end
end BealCM.FiveFibre
