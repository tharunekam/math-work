import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- The two relative affine charts really are finite free double covers,
with basis 1 and the ordinate over the polynomial base. -/
abbrev doubleCover {R : Type*} [CommRing R] (P : R[X]) := QuadraticAlgebra R[X] P 0

def doubleCoverBasis {R : Type*} [CommRing R] (P : R[X]) :
    Module.Basis (Fin 2) R[X] (doubleCover P) := QuadraticAlgebra.basis P 0

/-- Coefficient base change in either affine chart, preserving both free
coordinates. -/
def doubleCoverMap {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    (P : R[X]) (Q : S[X]) (hh : P.map f=Q) : doubleCover P→+*doubleCover Q where
  toFun v := ⟨v.re.map f,v.im.map f⟩
  map_zero' := by ext <;> simp
  map_one' := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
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

#print axioms doubleCoverMap_surjective
#print axioms doubleCoverMap_kernel
end
end BealCM.FiveFibre.IntegralTower
