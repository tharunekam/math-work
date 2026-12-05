import CanonicalInduction
import ProfileGeometry
import SixBounds
import TenCatalogueConclusion

namespace Erdos132.Coverage.CanonicalNineInterface
open Erdos132.PatternRestriction
open CanonicalGeometry Catalogue CanonicalScope CanonicalInterval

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
    (exclude : TenCatalogueConclusion.Exclusions)
    (models : Range Model 5359 5469)
    (sixRows : Range (fun i => Step 6 (codes i) 5470 5506) 5359 5469)
    (sevenRows : Range (fun i => Step 7 (codes i) 5507 5520) 5471 5506)
    (eightRows : Range (fun i => Step 8 (codes i) 5521 5524) 5507 5520) :
    Erdos132.TenDeletionGeometry.NineClassification := by
  have reject7 : ¬ Realizable (packed 7 (codes (5470 : Id))) := by
    have h := exclude (5470 : Id) (by decide)
    have size : sites (5470 : Id) = 7 := by decide
    exact (congrArg (fun n : Nat => ¬ Realizable (packed n (codes (5470 : Id)))) size).mp h
  have classified := CanonicalInduction.nine_known (retained roots reject) reject7
    models sixRows sevenRows eightRows
  intro d actual
  obtain ⟨i,_,_,size,⟨embedding⟩⟩ := classified d actual
  refine ⟨NineLookup.which i,⟨?_⟩⟩
  simpa only [Erdos132.TenDeletionTransport.Model,NineLookup.code_of i size] using embedding

end Erdos132.Coverage.CanonicalNineInterface
#print axioms Erdos132.Coverage.CanonicalNineInterface.retained
#print axioms Erdos132.Coverage.CanonicalNineInterface.nine
