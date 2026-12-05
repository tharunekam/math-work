import CanonicalInduction
import CanonicalComplete
import ProfileGeometry
import SixBounds
import TenCatalogueConclusion

namespace Erdos132.Coverage.CanonicalNineAssembly
open Erdos132.PatternRestriction
open CanonicalGeometry Catalogue

abbrev ImpossibleSix := ∀ i : Id, 524 ≤ i.val → i.val ≤ 5358 → ¬ Realizable (packed 6 (codes i))

theorem retained (roots : ProfileGeometry.RootCoverage) (reject : ImpossibleSix) : RetainedSix := by
  intro d realized
  obtain ⟨i,size,_,⟨e⟩⟩ := roots d realized
  obtain ⟨lo,hi⟩ := SixBounds.range_of_six i size
  by_cases bad : i.val ≤ 5358
  · exact (reject i lo bad (restrict_realization e realized)).elim
  · exact ⟨i,by omega,hi,size,⟨e⟩⟩

/-- The complete numerical intervals apply to the actual six-site classification,
including the unique seven-site failed representative before the final extensions. -/
theorem nine (roots : ProfileGeometry.RootCoverage) (reject : ImpossibleSix)
    (exclude : TenCatalogueConclusion.Exclusions) : Erdos132.TenDeletionGeometry.NineClassification := by
  have reject7 : ¬ Realizable (packed 7 (codes (5470 : Id))) := by
    have h := exclude (5470 : Id) (by decide)
    have size : sites (5470 : Id) = 7 := by decide
    simpa only [size] using h
  have classified := CanonicalInduction.nine_known (retained roots reject) reject7
    CanonicalComplete.model CanonicalComplete.six CanonicalComplete.seven CanonicalComplete.eight
  intro d actual
  obtain ⟨i,_,_,size,⟨embedding⟩⟩ := classified d actual
  refine ⟨NineLookup.which i,⟨?_⟩⟩
  simpa only [Erdos132.TenDeletionTransport.Model,NineLookup.code_of i size] using embedding

end Erdos132.Coverage.CanonicalNineAssembly
#print axioms Erdos132.Coverage.CanonicalNineAssembly.retained
#print axioms Erdos132.Coverage.CanonicalNineAssembly.nine
