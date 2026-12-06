import W863OrdinaryHodge
import W863StandardSegre
import W863SegreSmooth

/-! The fixed coordinate skeleton carries all ordinary rational classes in
the corresponding degree on the standard Segre variety. Its image commutes
with transport along any compatible change of ambient subspace. -/

namespace W863SegreHomologySupport

open CategoryTheory
open OMA.S_wp_hodge_conjecture W863SegreCalculus W863SegreCycles W863StandardSegre
open W863SingularClasses W863SingularInclusion W863HomologyImage

theorem standard_range (a b k : ℕ) (z : rationalHomology (2*k) (variety a b)) :
    z ∈ LinearMap.range (homologyInclusion (2*k) (support_subset a b k)).hom := by
  obtain ⟨c, hx, hs, hc, rfl⟩ := W863OrdinaryHodge.exists_smooth_representative
    (W863SegreSmooth.smoothProj_product a b) (2*k) z
  exact (fixed_support_iff (support_subset a b k) (2*k) c hx hc).mp
    (fixed_support k c hx hs hc)

/-- A continuous map on supporting spaces and a homeomorphism of ambient
subspaces transport surjectivity of the inclusion on genuine singular
homology. Commutation is required only as an equality of underlying points. -/
theorem transport {E E' : Type} [TopologicalSpace E] [TopologicalSpace E']
    {Y X : Set E} {Y' X' : Set E'} (sub : Y ⊆ X) (sub' : Y' ⊆ X')
    (eX : X ≃ₜ X') (fY : C(Y,Y'))
    (commutes : ∀ y : Y, (eX ⟨y.val, sub y.property⟩).val = (fY y).val)
    (j : ℕ) (covers : ∀ z : rationalHomology j X, z ∈ LinearMap.range (homologyInclusion j sub).hom)
    (z : rationalHomology j X') : z ∈ LinearMap.range (homologyInclusion j sub').hom := by
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj
    W863SingularChains.coefficients
  let e : TopCat.of X ≅ TopCat.of X' := TopCat.isoOfHomeo eX
  let f : TopCat.of Y ⟶ TopCat.of Y' := TopCat.ofHom fY
  have square : inclusion sub ≫ e.hom = f ≫ inclusion sub' :=
    ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (commutes y)
  have maps : homologyInclusion j sub ≫ (H.mapIso e).hom =
      H.map f ≫ homologyInclusion j sub' := by
    change H.map (inclusion sub) ≫ H.map e.hom = H.map f ≫ H.map (inclusion sub')
    rw [← H.map_comp, square, H.map_comp]
  obtain ⟨v, hv⟩ := covers ((H.mapIso e).inv z)
  change homologyInclusion j sub v = (H.mapIso e).inv z at hv
  refine ⟨H.map f v, ?_⟩
  have result := ConcreteCategory.congr_hom maps v
  change (H.mapIso e).hom (homologyInclusion j sub v) = homologyInclusion j sub' (H.map f v) at result
  exact result.symm.trans ((congrArg (fun q => (H.mapIso e).hom q) hv).trans
    (ModuleCat.hom_inv_apply (H.mapIso e) z))

end W863SegreHomologySupport
