import W863SingularHomology
import W863IntrinsicSupport

/-! The map on registered chains associated to a subspace inclusion is the categorical
singular chain map of that continuous inclusion. This identification is also natural on
Mathlib singular homology. -/

namespace W863SingularInclusion

open CategoryTheory
open OMA.S_wp_hodge_conjecture W863SingularSimplex W863SingularChains
open W863SingularHomology W863IntrinsicSupport

variable {E : Type} [TopologicalSpace E] {Y X : Set E}

/-- Inclusion of the two spaces, as a morphism in the category of topological spaces. -/
def inclusion (h : Y ⊆ X) : TopCat.of Y ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun y => ⟨y.1, h y.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem simplexEquiv_inclusion (h : Y ⊆ X) (j : ℕ) (s : SingularSimplex j Y) :
    simplexEquiv j X ((TopCat.toSSet.map (inclusion h)).app _ s) =
      subsetSimplex j h (simplexEquiv j Y s) :=
  ContinuousMap.ext fun _ => rfl

/-- The actual singular chain map of this topological inclusion. -/
noncomputable abbrev singularInclusion (h : Y ⊆ X) :
    rationalComplex Y ⟶ rationalComplex X :=
  SSet.chainComplexMap (TopCat.toSSet.map (inclusion h)) coefficients

theorem registeredι_subset (h : Y ⊆ X) (j : ℕ) (s : Simplex j Y) :
    registeredι s ≫ ModuleCat.ofHom (subsetChains j h) = registeredι (subsetSimplex j h s) := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun q => subsetChains_single j h s q

theorem inclusion_degree_naturality (h : Y ⊆ X) (j : ℕ) :
    (singularInclusion h).f j ≫ (degreeIso j X).hom =
      (degreeIso j Y).hom ≫ ModuleCat.ofHom (subsetChains j h) := by
  apply SSet.chainComplex_hom_ext (X := singularSet Y) (R := coefficients)
  intro s
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_degreeIso, simplexEquiv_inclusion,
    ← Category.assoc, ι_degreeIso, registeredι_subset]

/-- The inclusion as a chain map on the registered complex. The following identity
identifies every component with the explicitly defined map on finitely supported chains. -/
noncomputable def registeredInclusion (h : Y ⊆ X) :
    registeredComplex Y ⟶ registeredComplex X :=
  (chainIso Y).inv ≫ singularInclusion h ≫ (chainIso X).hom

theorem registeredInclusion_f (h : Y ⊆ X) (j : ℕ) :
    (registeredInclusion h).f j = ModuleCat.ofHom (subsetChains j h) := by
  change (degreeIso j Y).inv ≫ (singularInclusion h).f j ≫ (degreeIso j X).hom = _
  rw [inclusion_degree_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem inclusion_chain_naturality (h : Y ⊆ X) :
    singularInclusion h ≫ (chainIso X).hom = (chainIso Y).hom ≫ registeredInclusion h := by
  simp [registeredInclusion]

/-- The inclusion on ordinary rational singular homology. -/
noncomputable abbrev homologyInclusion (j : ℕ) (h : Y ⊆ X) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj coefficients).map
    (inclusion h)

theorem inclusion_homology_naturality (h : Y ⊆ X) (j : ℕ) :
    homologyInclusion j h ≫ (homologyIso j X).hom =
      (homologyIso j Y).hom ≫ HomologicalComplex.homologyMap (registeredInclusion h) j := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) j
  change H.map (singularInclusion h) ≫ H.map (chainIso X).hom =
    H.map (chainIso Y).hom ≫ H.map (registeredInclusion h)
  rw [← H.map_comp, inclusion_chain_naturality, H.map_comp]

end W863SingularInclusion
