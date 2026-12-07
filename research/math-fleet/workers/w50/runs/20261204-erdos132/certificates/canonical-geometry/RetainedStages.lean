import EarlyGeometryApplied
import AllSixRootObstructions
import CanonicalNineInterface
import CanonicalComplete
import FourFiveKeptBounds

namespace Erdos132.Coverage.RetainedStages
open Erdos132.PatternRestriction Catalogue CanonicalInduction

private theorem from_early {n lo hi : Nat} (neq : n≠6)
    (bounds : ∀ i : Id, sites i=n → kept i=true → lo≤i.val ∧ i.val≤hi)
    (known : ∀ d : Colouring n 4, Realizable d → HasRepresentative EarlyGeometry.Keep d) :
    Known n lo hi := by
  intro d actual
  obtain ⟨c,⟨i,sz,code,keep⟩,emb⟩ := known d actual
  have retained : kept i=true := by simpa only [EarlyPolicy.accepted,if_neg neq] using keep
  obtain ⟨low,high⟩ := bounds i sz retained
  exact ⟨i,low,high,sz,by simpa only [code] using emb⟩

theorem four : Known 4 1 21 :=
  from_early (by decide) (fun i => (FourFiveKeptBounds.all i).1)
    (EarlyGeometry.four AlgebraicCatalogue.excluded_unrealizable)

theorem five : Known 5 255 523 :=
  from_early (by decide) (fun i => (FourFiveKeptBounds.all i).2)
    (EarlyGeometry.five AlgebraicCatalogue.excluded_unrealizable Early.Level5.all_kept)

theorem six : Known 6 5359 5469 :=
  CanonicalNineInterface.retained EarlyGeometry.six_site_root SixForbidden.all_impossible

private theorem masks : CanonicalGeometry.SixMasks :=
  CanonicalGeometry.six_masks six CanonicalComplete.model

private theorem reject5470 : ¬ Realizable (packed 7 (codes (5470 : Id))) := by
  have h := AlgebraicCatalogue.excluded_unrealizable (5470 : Id) (by decide)
  have size : sites (5470 : Id) = 7 := by decide
  exact (congrArg (fun n : Nat => ¬ Realizable (packed n (codes (5470 : Id)))) size).mp h

theorem seven : Known 7 5471 5506 :=
  CanonicalInduction.seven_known (CanonicalInduction.advance six masks CanonicalComplete.six) reject5470

theorem eight : Known 8 5507 5520 :=
  CanonicalInduction.advance seven masks CanonicalComplete.seven

theorem nine : Known 9 5521 5524 :=
  CanonicalInduction.advance eight masks CanonicalComplete.eight

end Erdos132.Coverage.RetainedStages
#print axioms Erdos132.Coverage.RetainedStages.four
#print axioms Erdos132.Coverage.RetainedStages.five
#print axioms Erdos132.Coverage.RetainedStages.six
#print axioms Erdos132.Coverage.RetainedStages.seven
#print axioms Erdos132.Coverage.RetainedStages.eight
#print axioms Erdos132.Coverage.RetainedStages.nine
