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

/-- Surjectivity on homology descends through a retraction of ambient spaces
when its projection carries the old supporting set into the new one. -/
theorem transport_retract {E E' : Type} [TopologicalSpace E] [TopologicalSpace E']
    {Y X : Set E} {Y' X' : Set E'} (sub : Y ⊆ X) (sub' : Y' ⊆ X')
    (p : C(X,X')) (s : C(X',X)) (ps : ∀ x, p (s x) = x) (fY : C(Y,Y'))
    (commutes : ∀ y : Y, (p ⟨y.val, sub y.property⟩).val = (fY y).val)
    (j : ℕ) (covers : ∀ z : rationalHomology j X, z ∈ LinearMap.range (homologyInclusion j sub).hom)
    (z : rationalHomology j X') : z ∈ LinearMap.range (homologyInclusion j sub').hom := by
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj
    W863SingularChains.coefficients
  let P : TopCat.of X ⟶ TopCat.of X' := TopCat.ofHom p
  let S : TopCat.of X' ⟶ TopCat.of X := TopCat.ofHom s
  let F : TopCat.of Y ⟶ TopCat.of Y' := TopCat.ofHom fY
  have split : S ≫ P = 𝟙 (TopCat.of X') := ConcreteCategory.hom_ext _ _ ps
  have square : inclusion sub ≫ P = F ≫ inclusion sub' :=
    ConcreteCategory.hom_ext _ _ fun y => Subtype.ext (commutes y)
  have natural : homologyInclusion j sub ≫ H.map P = H.map F ≫ homologyInclusion j sub' := by
    change H.map (inclusion sub) ≫ H.map P = H.map F ≫ H.map (inclusion sub')
    rw [← H.map_comp, square, H.map_comp]
  have proj : H.map S ≫ H.map P = 𝟙 _ := by rw [← H.map_comp, split, H.map_id]
  obtain ⟨v, hv⟩ := covers (H.map S z)
  change homologyInclusion j sub v = H.map S z at hv
  refine ⟨H.map F v, ?_⟩
  have eq := ConcreteCategory.congr_hom natural v
  change H.map P (homologyInclusion j sub v) = homologyInclusion j sub' (H.map F v) at eq
  rw [hv] at eq
  exact eq.symm.trans (ConcreteCategory.congr_hom proj z)

/-- A continuous map on supporting spaces and a homeomorphism of ambient
subspaces transport surjectivity of the inclusion on genuine singular
homology. Commutation is required only as an equality of underlying points. -/
theorem transport {E E' : Type} [TopologicalSpace E] [TopologicalSpace E']
    {Y X : Set E} {Y' X' : Set E'} (sub : Y ⊆ X) (sub' : Y' ⊆ X')
    (eX : X ≃ₜ X') (fY : C(Y,Y'))
    (commutes : ∀ y : Y, (eX ⟨y.val, sub y.property⟩).val = (fY y).val)
    (j : ℕ) (covers : ∀ z : rationalHomology j X, z ∈ LinearMap.range (homologyInclusion j sub).hom)
    (z : rationalHomology j X') : z ∈ LinearMap.range (homologyInclusion j sub').hom :=
  transport_retract sub sub' ⟨eX, eX.continuous⟩ ⟨eX.symm, eX.symm.continuous⟩ eX.apply_symm_apply
    fY commutes j covers z

end W863SegreHomologySupport
