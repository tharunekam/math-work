import FiveValuativeExtension
import FiveCoordinateRing
import FiveAffineChartUnits

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- Coefficient base change in either affine chart, preserving both free
coordinates. -/
def doubleCoverMap {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    (P : R[X]) (Q : S[X]) (hh : P.map f=Q) : doubleCover P→+*doubleCover Q where
  toFun v := ⟨v.re.map f,v.im.map f⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hh]

theorem doubleCoverMap_surjective {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    (sur : Function.Surjective f) (P : R[X]) (Q : S[X]) (hh : P.map f=Q) :
    Function.Surjective (doubleCoverMap f P Q hh) := by
  intro v
  obtain ⟨a,ha⟩ := Polynomial.map_surjective f sur v.re
  obtain ⟨b,hb⟩ := Polynomial.map_surjective f sur v.im
  exact ⟨⟨a,b⟩,QuadraticAlgebra.ext ha hb⟩

theorem doubleCoverMap_kernel {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    (P : R[X]) (Q : S[X]) (hh : P.map f=Q) (v : doubleCover P) :
    doubleCoverMap f P Q hh v=0 ↔ (∀n,f (v.re.coeff n)=0) ∧ ∀n,f (v.im.coeff n)=0 := by
  constructor
  · intro he
    have hr := congrArg QuadraticAlgebra.re he
    have hi := congrArg QuadraticAlgebra.im he
    constructor
    · intro n; simpa [doubleCoverMap] using congrArg (fun p:S[X]=>p.coeff n) hr
    · intro n; simpa [doubleCoverMap] using congrArg (fun p:S[X]=>p.coeff n) hi
  · rintro ⟨hr,hi⟩
    apply QuadraticAlgebra.ext
    · ext n; simp [doubleCoverMap,hr]
    · ext n; simp [doubleCoverMap,hi]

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
