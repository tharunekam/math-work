import TenCatalogueConclusion
import SixBounds

namespace Erdos132.RetainedRootGeometry

open Erdos132.PlanarGram Erdos132.PatternRestriction
open Erdos132.Coverage Erdos132.Coverage.Catalogue
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

abbrev ImpossibleRoots :=
  ∀ i : Id, 524 ≤ i.val → i.val ≤ 5358 → ¬ Realizable (packed 6 (codes i))

abbrev RetainedJoins :=
  ∀ i : Id, 5359 ≤ i.val → i.val ≤ 5469 → sites i = 6 → ReducedExcluded.excluded i = false →
    ∀ t : TriangleJoin.Triple, ∃ j : Id,
      (ReducedExcluded.excluded j = true ∨ kept j = true ∧ sites j = 9) ∧
      ProfileOrbit.Embeds (ProfileOrbit.model (sites j) (codes j)) (ProfileReindex.full (codes i) t)

/-- After restricting an actual realization to six sites, it suffices to
classify triples at the 111 retained roots. The other 4,835 six-site roots
are rejected by their own geometric impossibility proofs. -/
theorem realized_join (reject : ImpossibleRoots) (joins : RetainedJoins) :
    ProfileGeometry.RealizedJoinCoverage := by
  intro i size allowed actual t
  obtain ⟨lo,hi⟩ := SixBounds.range_of_six i size
  by_cases bad : i.val ≤ 5358
  · exact (reject i lo bad actual).elim
  · exact joins i (by omega) hi size allowed t

theorem classify (roots : ProfileGeometry.RootCoverage) (exclude : TenCatalogueConclusion.Exclusions)
    (reject : ImpossibleRoots) (joins : RetainedJoins) :
    Erdos132.TenDeletionGeometry.NineClassification := by
  intro d actual
  obtain ⟨i,_,nine,⟨e⟩⟩ := ProfileGeometry.nine_of_realized_roots
    roots (realized_join reject joins) exclude d actual
  refine ⟨NineLookup.which i,⟨?_⟩⟩
  simpa only [TenDeletionTransport.Model,NineLookup.code_of i nine] using e

private theorem few (models : TenDeletionGeometry.NineClassification)
    (A : Finset Plane) (size : A.card = 9) (spectrum : (NineTenReduction.spectrum A).card ≤ 4) :
    3 ≤ (rareDistances A).card ∧ (NineTenReduction.spectrum A).card = 4 ∧
      ((∀ u ∈ NineTenReduction.spectrum A, pairMultiplicity A u ≤ 11) →
        ∀ z ∈ A, ∀ u ∈ NineTenReduction.spectrum A, (A.filter (fun w => dist z w = u)).card = 2) := by
  classical
  obtain ⟨p,x,d,inject,edge,_⟩ := PaletteEncoding.exists_encoding A size (by decide : 0 < 4) spectrum
  have actual : Realizable d :=
    ⟨fun i => (p i).val,x,Subtype.val_injective.comp p.injective,inject,edge⟩
  obtain ⟨m,⟨e⟩⟩ := models d actual
  exact NineCatalogueGeometry.from_retained_embedding A p m d x inject edge e spectrum

/-- Both cardinalities in the original rare-distance problem. Beyond the
four-to-six data and ten-site deletion theorem these use only the exact
six-site algebraic exclusions and the 111 retained geometric joins. -/
theorem nine_and_ten (roots : ProfileGeometry.RootCoverage) (exclude : TenCatalogueConclusion.Exclusions)
    (reject : ImpossibleRoots) (joins : RetainedJoins) :
    (∀ A : Finset Plane, A.card = 9 → 2 ≤ (rareDistances A).card) ∧
    (∀ A : Finset Plane, A.card = 10 → 5 ≤ (NineTenReduction.spectrum A).card ∧
      2 ≤ (rareDistances A).card) := by
  have models := classify roots exclude reject joins
  constructor
  · intro A size
    apply NineTenReduction.nine_of_four_colour_cases A size
    intro spectrum
    exact (by decide : 2 ≤ 3).trans (few models A size spectrum).1
  · intro A size
    have lengths := TenDeletionSpectrum.five_distances models A size
    refine ⟨lengths,NineTenReduction.ten_of_four_colour_cases A size lengths ?_⟩
    intro B cardB small
    exact (few models B cardB small).2

end Erdos132.RetainedRootGeometry

#print axioms Erdos132.RetainedRootGeometry.realized_join
#print axioms Erdos132.RetainedRootGeometry.classify
#print axioms Erdos132.RetainedRootGeometry.nine_and_ten
