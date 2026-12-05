module
public import RetainedRootAssembly
public import RetainedSixPublicClassification
public import AllSixRootObstructions

public section

namespace Erdos132.NineTenComplete

open Erdos132.PlanarGram Erdos132.Coverage
open OMA.S_erdos_132 (rareDistances)

/-- Every realizable nine-site four-colouring embeds one of the four surviving models. -/
theorem classify : TenDeletionGeometry.NineClassification :=
  RetainedRootAssembly.classify SixForbidden.all_impossible RetainedSixPublicClassification.classify

/-- The canonical rare-distance lower bound on every set of nine or ten plane sites. -/
theorem nine_and_ten :
    (∀ A : Finset Plane, A.card = 9 → 2 ≤ (rareDistances A).card) ∧
    (∀ A : Finset Plane, A.card = 10 → 5 ≤ (NineTenReduction.spectrum A).card ∧
      2 ≤ (rareDistances A).card) :=
  RetainedRootAssembly.nine_and_ten SixForbidden.all_impossible RetainedSixPublicClassification.classify

end Erdos132.NineTenComplete

#print axioms Erdos132.NineTenComplete.classify
#print axioms Erdos132.NineTenComplete.nine_and_ten
