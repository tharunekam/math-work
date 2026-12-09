import FiveValuativeExtension
import FiveCoordinateRing
import FiveAffineChartUnits

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- A square root of minus one identifies the reciprocal special chart
s²=t−t⁵ with the same odd quintic model used for its affine chart. -/
def oppositeBranchEquiv {R : Type*} [CommRing R] (P : R) (i : R) (hi : i^2= -1) :
    QuadraticAlgebra R (-P) 0 ≃+* QuadraticAlgebra R P 0 where
  toFun a := ⟨a.re,i*a.im⟩
  invFun a := ⟨a.re,(-i)*a.im⟩
  left_inv a := by ext <;> simp <;> linear_combination -(a.im)*hi
  right_inv a := by ext <;> simp <;> linear_combination -(a.im)*hi
  map_add' a b := by ext <;> simp [mul_add]
  map_mul' a b := by
    ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    <;> first | ring | linear_combination -(P*a.im*b.im)*hi

/-- In particular both reduced affine charts have only constant units
over an algebraic residue extension, not merely on its rational points. -/
theorem geometric_chart_units {k : Type*} [Field k] (P Q : k[X])
    (hp : P=X^5-X) (hq : Q=X-X^5) (u : doubleCover P) (v : doubleCover Q)
    (hu : IsUnit u) (hv : IsUnit v) :
    (∃x:k,x≠0 ∧ u=algebraMap k[X] _ (C x)) ∧
    (∃x:k,x≠0 ∧ v=algebraMap k[X] _ (C x)) := by
  apply FormalPicard.two_chart_units_constant P Q _ _ u v hu hv
  · rw [hp]; compute_degree!
  · rw [hq]; compute_degree!

#print axioms doubleCoverMap_surjective
#print axioms doubleCoverMap_kernel
#print axioms oppositeBranchEquiv
#print axioms geometric_chart_units
end
end BealCM.FiveFibre.IntegralTower
