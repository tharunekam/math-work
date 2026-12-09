import FivePointProductClasses
import Mathlib.Logic.Equiv.Fin.Basic

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- A finite family of actual integral sections on the common ordinate open. -/
structure GoodPointFamily {R : Type*} [CommRing R] (P : R[X]) where
  count : ℕ
  abscissae : Fin count → R
  ordinates : Fin count → R
  onCurve : ∀ j, (ordinates j) ^ 2 = P.eval (abscissae j)
  ordinateUnit : ∀ j, IsUnit (ordinates j)

namespace GoodPointFamily

variable {R : Type*} [CommRing R] {P : R[X]}

def empty (P : R[X]) : GoodPointFamily P where
  count := 0
  abscissae := Fin.elim0
  ordinates := Fin.elim0
  onCurve := Fin.elim0
  ordinateUnit := Fin.elim0

def append (first second : GoodPointFamily P) : GoodPointFamily P where
  count := first.count + second.count
  abscissae j := Sum.elim first.abscissae second.abscissae (finSumFinEquiv.symm j)
  ordinates j := Sum.elim first.ordinates second.ordinates (finSumFinEquiv.symm j)
  onCurve := by
    intro j
    cases equation : (finSumFinEquiv.symm j : Fin first.count ⊕ Fin second.count) with
    | inl index => simpa only [equation, Sum.elim_inl] using first.onCurve index
    | inr index => simpa only [equation, Sum.elim_inr] using second.onCurve index
  ordinateUnit := by
    intro j
    cases equation : (finSumFinEquiv.symm j : Fin first.count ⊕ Fin second.count) with
    | inl index => simpa only [equation, Sum.elim_inl] using first.ordinateUnit index
    | inr index => simpa only [equation, Sum.elim_inr] using second.ordinateUnit index

def opposite (family : GoodPointFamily P) : GoodPointFamily P where
  count := family.count
  abscissae := family.abscissae
  ordinates j := -family.ordinates j
  onCurve j := by simpa only [neg_sq] using family.onCurve j
  ordinateUnit j := (family.ordinateUnit j).neg

def toClass {k : Type*} [Field k] (f : R →+* k)
    [IsDedekindDomain (doubleCover (P.map f))]
    (family : GoodPointFamily P) : ClassGroup (doubleCover (P.map f)) :=
  pointProductClass (P.map f)
    (fun j => f (family.abscissae j)) (fun j => f (family.ordinates j))

theorem empty_class {k : Type*} [Field k] (f : R →+* k)
    [IsDedekindDomain (doubleCover (P.map f))] :
    (empty P).toClass f = 1 := by
  apply (point_product_class_one_iff _ _ _).mpr
  have product :
      (∏ j : Fin 0, pointIdeal (P.map f)
        (f ((empty P).abscissae j)) (f ((empty P).ordinates j))) = 1 := by simp
  simpa only [product] using
    (inferInstance : (1 : Ideal (doubleCover (P.map f))).IsPrincipal)

theorem append_class {k : Type*} [Field k] (f : R →+* k)
    [IsDedekindDomain (doubleCover (P.map f))]
    (first second : GoodPointFamily P) :
    (first.append second).toClass f = first.toClass f * second.toClass f := by
  have product :
      (∏ j : Fin (first.count + second.count),
        pointIdeal (P.map f) (f ((first.append second).abscissae j))
          (f ((first.append second).ordinates j))) =
      (∏ j : Fin first.count,
        pointIdeal (P.map f) (f (first.abscissae j)) (f (first.ordinates j))) *
      (∏ j : Fin second.count,
        pointIdeal (P.map f) (f (second.abscissae j)) (f (second.ordinates j))) := by
    calc
      _ = ∏ j : Fin first.count ⊕ Fin second.count,
          pointIdeal (P.map f)
            (f (Sum.elim first.abscissae second.abscissae j))
            (f (Sum.elim first.ordinates second.ordinates j)) :=
        Fintype.prod_equiv finSumFinEquiv.symm _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.prod_sum_type]
  unfold toClass pointProductClass
  rw [← map_mul]
  apply congrArg ClassGroup.mk0
  exact Subtype.ext product

theorem opposite_class {κ k : Type*} [Field κ] [CharP κ 5] [Field k]
    (q : R →+* κ) [IsLocalHom q] (model : P.map q = X ^ 5 - X)
    (f : R →+* k) [IsDedekindDomain (doubleCover (P.map f))]
    (family : GoodPointFamily P) :
    family.opposite.toClass f = (family.toClass f)⁻¹ := by
  have product : family.toClass f * family.opposite.toClass f = 1 := by
    change pointProductClass (P.map f)
        (fun j => f (family.abscissae j)) (fun j => f (family.ordinates j)) *
      pointProductClass (P.map f)
        (fun j => f (family.abscissae j)) (fun j => f (-family.ordinates j)) = 1
    rw [← point_product_class_mul]
    apply (point_product_class_one_iff _ _ _).mpr
    refine ⟨algebraMap k[X] (doubleCover (P.map f))
      (∏ j : Fin family.count, X - C (f (family.abscissae j))), ?_⟩
    rw [Fintype.prod_sum_type]
    exact point_product_opposite_pair_basechange q f P model
      family.abscissae family.ordinates family.onCurve
  calc
    family.opposite.toClass f =
        (family.toClass f)⁻¹ * (family.toClass f * family.opposite.toClass f) := by group
    _ = (family.toClass f)⁻¹ := by rw [product, mul_one]

#print axioms empty
#print axioms append
#print axioms opposite
#print axioms toClass
#print axioms empty_class
#print axioms append_class
#print axioms opposite_class

end GoodPointFamily
end
end BealCM.FiveFibre.GeometricOdd
