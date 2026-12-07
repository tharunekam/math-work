import FiveRootPhysical
import FiveRootBank
import FiveSignedPhysical

namespace Erdos132.FiveSixSeed
open Erdos132.PatternRestriction (Colouring Realizable)
open Erdos132.SixHereditary (Padded addRow Has Complete)
open Erdos132.PhysicalPrimaryCatalogue (Covers)

private theorem parents : pages.map Page.root = Erdos132.FourSixClassification.keys := by
  decide +kernel

/-- Every equality graph of five distinct Euclidean sites with at most six
squared distances is isomorphic to one of the 922 retained roots. The
normalizing permutation retains all six available names, including names
unused by its four-site parent. -/
theorem full : Complete 5 positiveKeys.toList := by
  apply Erdos132.SixHereditary.step Erdos132.FourSixClassification.full
  intro k member hk v live
  rw [←parents] at member
  obtain ⟨p,mem,equal⟩ := List.mem_map.mp member
  subst k
  have good := List.all_eq_true.mp checked p mem
  have tests := (Bool.and_eq_true.mp good).2
  have one := List.all_eq_true.mp tests (rowCode v) (List.mem_range.mpr (rowCode_lt v))
  have observed : Realizable (addRow (Padded 4 p.root hk) (row (rowCode v))) := by
    simpa only [row_decode] using live
  have accepted := accept_branch denied p.root hk (rowCode v) _ observed one
  simpa only [row_decode] using accepted

theorem physical : Covers 5 6 positiveKeys.toList :=
  Erdos132.SixHereditary.covers_of_complete full

end Erdos132.FiveSixSeed
#print axioms Erdos132.FiveSixSeed.full
#print axioms Erdos132.FiveSixSeed.physical
