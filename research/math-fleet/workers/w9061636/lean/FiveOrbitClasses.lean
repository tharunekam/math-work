import FiveTranslationFibre
import FiveCoordinateRing
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Algebra.CharP.Algebra

open scoped BigOperators

namespace BealCM.FiveFibre

abbrev FI (R : Type*) [CommRing R] [IsDomain R] := FractionalIdeal (nonZeroDivisors R) (FractionRing R)

/-- The principal product of point ideals makes *every* point ideal
invertible. This argument needs only an integral domain. It does not assume
that the coordinate ring has already been supplied with a Dedekind structure. -/
theorem principal_product_classes {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι]
    (I : ι→Ideal R) (z : R) (hz : z≠0) (hI : ∏ i, I i=Ideal.span {z}) :
    ∃ units : ι → (FI R)ˣ, (∀ i, (units i : FI R)=(I i : FI R)) ∧
      (∏ i, ClassGroup.mk (FractionRing R) (units i))=1 := by
  classical
  let emb := FractionalIdeal.coeIdealHom (nonZeroDivisors R) (FractionRing R)
  let all := ∏ i, emb (I i)
  have hall : all = emb (Ideal.span {z}) := by
    simpa [all,map_prod] using congrArg emb hI
  let t : (FractionRing R)ˣ := Units.mk0 (algebraMap R (FractionRing R) z)
    (by intro h; apply hz; apply IsFractionRing.injective R (FractionRing R); simpa using h)
  have hallunit : IsUnit all := by
    refine ⟨toPrincipalIdeal R (FractionRing R) t,?_⟩
    rw [hall,coe_toPrincipalIdeal,FractionalIdeal.coeIdealHom_apply,FractionalIdeal.coeIdeal_span_singleton]
    rfl
  have each (j : ι) : IsUnit (emb (I j)) := by
    apply isUnit_of_mul_isUnit_left (y := ∏ i ∈ Finset.univ.erase j, emb (I i))
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact hallunit
  let units : ι→(FI R)ˣ := fun j => (each j).unit
  have hu (i : ι) : (units i : FI R)=(I i : FI R) := (each i).unit_spec
  refine ⟨units,hu,?_⟩
  rw [← map_prod]
  have hp : ((∏ i,units i : (FI R)ˣ) : FI R) = (Ideal.span {z} : Ideal R) := by
    calc
      _ = ∏ i, emb (I i) := by simp [Units.val_prod, hu,emb]
      _ = emb (Ideal.span {z}) := hall
  exact (ClassGroup.mk_eq_one_of_coe_ideal hp).mpr ⟨z,hz,rfl⟩

/-- The five points in any horizontal orbit of the genuine affine
hyperelliptic special fibre have class product one, over every extension of
its characteristic-five ground field. -/
theorem fibre_orbit_classes {k : Type*} [Field k] [CharP k 5] (c u v : k)
    (hp : v^2=u^5-u+c) :
    let A := CurveRing c
    let ι := constantMap c
    let m := ι.comp (ZMod.castHom (dvd_refl 5) k)
    let I : ZMod 5 → Ideal A := fun j =>
      Ideal.span {fibreY c-ι v} ⊔ Ideal.span {fibreX c-(ι u+m j)}
    ∃ units : ZMod 5 → (FI A)ˣ, (∀ j, (units j : FI A)=(I j : FI A)) ∧
      (∏ j, ClassGroup.mk (FractionRing A) (units j))=1 := by
  haveI : CharP (CurveRing c) 5 := charP_of_injective_ringHom (constantMap c).injective 5
  apply principal_product_classes _ (fibreY c-constantMap c v) (fibreY_ne_constant c v)
  apply translation_orbit_principal _ _ _ _ _ (constantMap c c) (genuine_curve_equation c)
  simpa only [map_pow,map_add,map_sub] using congrArg (constantMap c) hp

#print axioms principal_product_classes
#print axioms fibre_orbit_classes
end BealCM.FiveFibre
