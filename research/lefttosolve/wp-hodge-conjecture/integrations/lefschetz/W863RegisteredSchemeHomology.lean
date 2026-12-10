import W863RegisteredSchemePairs
import W863HomologyImage
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology

/-! A rational chain carried up to a boundary by a registered algebraic support
is exactly a homology class in the image of the associated closed immersion. -/

namespace W863RegisteredSchemeHomology

open CategoryTheory AlgebraicGeometry OMA.S_wp_hodge_conjecture
open W863SingularChains W863SingularClasses W863SingularInclusion W863HomologyImage

private noncomputable abbrev H (j : ℕ) :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj coefficients

noncomputable def transport {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (j : ℕ) (e : A ≃ₜ B) : rationalHomology j A ≅ rationalHomology j B :=
  (H j).mapIso (TopCat.isoOfHomeo (X := TopCat.of A) (Y := TopCat.of B) e)

noncomputable def schemeMap {C B : Over (Spec (CommRingCat.of ℂ))} (j : ℕ) (i : C ⟶ B) :
    rationalHomology j (ComplexPoint C) ⟶ rationalHomology j (ComplexPoint B) :=
  (H j).map (TopCat.ofHom (Point.continuousMap i))

/-- The linear map is definitionally the singular-homology map used by the donor. -/
theorem schemeMap_hom {C B : Over (Spec (CommRingCat.of ℂ))} (j : ℕ) (i : C ⟶ B) :
    (schemeMap j i).hom =
      AlgebraicTopology.Singular.homologyMap ℚ j (TopCat.ofHom (Point.continuousMap i)) := rfl

variable {n : ℕ} {X Y : Set (HSpace n)} {B C : Over (Spec (CommRingCat.of ℂ))}

theorem square (i : C ⟶ B) (incl : Y ⊆ X)
    (eX : ComplexPoint B ≃ₜ X) (eY : ComplexPoint C ≃ₜ Y)
    (comm : ∀ z : ComplexPoint C, (eX (Point.map i z)).val = (eY z).val) (j : ℕ) :
    schemeMap j i ≫ (transport j eX).hom = (transport j eY).hom ≫ homologyInclusion j incl := by
  let tx : TopCat.of (ComplexPoint B) ≅ TopCat.of X := TopCat.isoOfHomeo eX
  let ty : TopCat.of (ComplexPoint C) ≅ TopCat.of Y := TopCat.isoOfHomeo eY
  have h : TopCat.ofHom (Point.continuousMap i) ≫ tx.hom = ty.hom ≫ inclusion incl :=
    TopCat.ext fun z => Subtype.ext (comm z)
  change (H j).map (TopCat.ofHom (Point.continuousMap i)) ≫ (H j).map tx.hom =
    (H j).map ty.hom ≫ (H j).map (inclusion incl)
  simpa only [Functor.map_comp] using congrArg (fun f => (H j).map f) h

theorem image_iff (i : C ⟶ B) (incl : Y ⊆ X)
    (eX : ComplexPoint B ≃ₜ X) (eY : ComplexPoint C ≃ₜ Y)
    (comm : ∀ z : ComplexPoint C, (eX (Point.map i z)).val = (eY z).val)
    (j : ℕ) (a : rationalHomology j X) :
    a ∈ LinearMap.range (homologyInclusion j incl).hom ↔
      (transport j eX).inv a ∈ LinearMap.range (schemeMap j i).hom := by
  let ex := transport j eX
  let ey := transport j eY
  have natural (u : rationalHomology j (ComplexPoint C)) :
      ex.hom (schemeMap j i u) = homologyInclusion j incl (ey.hom u) :=
    ConcreteCategory.congr_hom (square i incl eX eY comm j) u
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨ey.inv u, ?_⟩
    calc
      schemeMap j i (ey.inv u) = ex.inv (ex.hom (schemeMap j i (ey.inv u))) :=
        (ModuleCat.inv_hom_apply ex _).symm
      _ = ex.inv (homologyInclusion j incl (ey.hom (ey.inv u))) :=
        congrArg (fun z => ex.inv z) (natural (ey.inv u))
      _ = _ := congrArg (fun z => ex.inv (homologyInclusion j incl z)) (ModuleCat.hom_inv_apply ey u)
  · rintro ⟨u, hu⟩
    refine ⟨ey.hom u, ?_⟩
    calc
      homologyInclusion j incl (ey.hom u) = ex.hom (schemeMap j i u) := (natural u).symm
      _ = ex.hom (ex.inv a) := congrArg (fun z => ex.hom z) hu
      _ = a := ModuleCat.hom_inv_apply ex a

/-- The schemes, their closed immersion and the topological identifications are
chosen once for the pair. The characterization then holds for every rational
cycle, in every degree, with the registered boundary and support conditions. -/
theorem registered_support_image (hX : ProjAlg n X) (hY : ProjAlg n Y) (incl : Y ⊆ X) :
    ∃ (B C : Over (Spec (CommRingCat.of ℂ))) (i : C ⟶ B),
      IsClosedImmersion i.left ∧ IsProjective B.hom ∧ IsProjective C.hom ∧
      ∃ (eX : ComplexPoint B ≃ₜ X) (eY : ComplexPoint C ≃ₜ Y),
        (∀ z : ComplexPoint C, (eX (Point.map i z)).val = (eY z).val) ∧
        ∀ (j : ℕ) (c : Chain j (HSpace n)) (hc : ChainIn X c) (hz : IsCycle c),
          (∃ a : Chain j (HSpace n), ChainIn Y a ∧ IsCycle a ∧
            ∃ b : Chain (j + 1) (HSpace n), ChainIn X b ∧ boundary j b = c - a) ↔
          (transport j eX).inv (supportedClass j X c hc hz) ∈ LinearMap.range
            (AlgebraicTopology.Singular.homologyMap ℚ j (TopCat.ofHom (Point.continuousMap i))) := by
  obtain ⟨B, C, i, hi, hB, hC, _, _, eX, eY, comm⟩ :=
    W863RegisteredSchemePairs.exists_closed_immersion hX hY incl
  exact ⟨B, C, i, hi, hB, hC, eX, eY, comm, fun j c hc hz =>
    (fixed_support_iff incl j c hc hz).trans (image_iff i incl eX eY comm j _)⟩

end W863RegisteredSchemeHomology
