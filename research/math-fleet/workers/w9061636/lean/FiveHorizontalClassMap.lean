import FiveGoodPointFamily
import FivePointClassReduction

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

variable {R k κ : Type*} [CommRing R] [Field k] [Field κ] [CharP κ 5]
    (P : R[X]) (q : R →+* κ) [IsLocalHom q]
    (model : P.map q = X ^ 5 - X) (f : R →+* k)
    [IsDedekindDomain (doubleCover (P.map f))]

/-- The actual subgroup of generic affine classes represented by
finite integral unit-ordinate point families. -/
def goodHorizontalClasses : Subgroup (ClassGroup (doubleCover (P.map f))) where
  carrier := {x | ∃ family : GoodPointFamily P, family.toClass f = x}
  one_mem' := ⟨GoodPointFamily.empty P, GoodPointFamily.empty_class f⟩
  mul_mem' := by
    rintro x y ⟨first, rfl⟩ ⟨second, rfl⟩
    exact ⟨first.append second, GoodPointFamily.append_class f first second⟩
  inv_mem' := by
    rintro x ⟨family, rfl⟩
    exact ⟨family.opposite, GoodPointFamily.opposite_class q model f family⟩

def goodHorizontalClassOfFamily (family : GoodPointFamily P) :
    goodHorizontalClasses P q model f :=
  ⟨family.toClass f, family, rfl⟩

def goodHorizontalRepresentative (x : goodHorizontalClasses P q model f) :
    GoodPointFamily P := Classical.choose x.property

theorem good_horizontal_representative_class (x : goodHorizontalClasses P q model f) :
    (goodHorizontalRepresentative P q model f x).toClass f = x.val :=
  Classical.choose_spec x.property

variable [IsDedekindDomain (doubleCover (P.map q))]

/-- Representative independence turns actual point reduction into a
homomorphism on the actual horizontal subgroup. -/
def goodHorizontalSpecialization
    (respects : ∀ first second : GoodPointFamily P,
      first.toClass f = second.toClass f → first.toClass q = second.toClass q) :
    goodHorizontalClasses P q model f →* ClassGroup (doubleCover (P.map q)) where
  toFun x := (goodHorizontalRepresentative P q model f x).toClass q
  map_one' := by
    let chosen := goodHorizontalRepresentative P q model f 1
    have same : chosen.toClass f = (GoodPointFamily.empty P).toClass f := by
      rw [GoodPointFamily.empty_class]
      exact good_horizontal_representative_class P q model f 1
    exact (respects chosen (GoodPointFamily.empty P) same).trans
      (GoodPointFamily.empty_class q)
  map_mul' x y := by
    let chosen := goodHorizontalRepresentative P q model f (x * y)
    let first := goodHorizontalRepresentative P q model f x
    let second := goodHorizontalRepresentative P q model f y
    have same : chosen.toClass f = (first.append second).toClass f := by
      rw [GoodPointFamily.append_class]
      change (goodHorizontalRepresentative P q model f (x * y)).toClass f =
        (goodHorizontalRepresentative P q model f x).toClass f *
          (goodHorizontalRepresentative P q model f y).toClass f
      rw [good_horizontal_representative_class, good_horizontal_representative_class,
        good_horizontal_representative_class]
      rfl
    exact (respects chosen (first.append second) same).trans
      (GoodPointFamily.append_class q first second)

theorem good_horizontal_specialization_apply
    (respects : ∀ first second : GoodPointFamily P,
      first.toClass f = second.toClass f → first.toClass q = second.toClass q)
    (x : goodHorizontalClasses P q model f) (family : GoodPointFamily P)
    (represents : family.toClass f = x.val) :
    goodHorizontalSpecialization P q model f respects x = family.toClass q :=
  respects (goodHorizontalRepresentative P q model f x) family
    ((good_horizontal_representative_class P q model f x).trans represents.symm)

theorem good_horizontal_specialization_family
    (respects : ∀ first second : GoodPointFamily P,
      first.toClass f = second.toClass f → first.toClass q = second.toClass q)
    (family : GoodPointFamily P) :
    goodHorizontalSpecialization P q model f respects
      (goodHorizontalClassOfFamily P q model f family) = family.toClass q :=
  good_horizontal_specialization_apply P q model f respects _ family rfl

#print axioms goodHorizontalClasses
#print axioms goodHorizontalClassOfFamily
#print axioms goodHorizontalRepresentative
#print axioms good_horizontal_representative_class
#print axioms goodHorizontalSpecialization
#print axioms good_horizontal_specialization_apply
#print axioms good_horizontal_specialization_family

end
end BealCM.FiveFibre.GeometricOdd
