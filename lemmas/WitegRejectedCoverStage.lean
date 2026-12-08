import WitegRejectedCoverProgress
import WitegRejectedCoverPremise
import WitegRejectedRow5849
import WitegRejectedRow9209
import WitegRejectedRow11621
import WitegRejectedRow12097
import WitegRejectedRow14449

namespace WitegRejectedCover
open WitegForest

def checkedOrdinary : List Nat := [5849,9209,11621,12097]
def checkedHoles : List Nat := [14449]

theorem ordinaryDone : RowProofs .ordinary checkedOrdinary :=
  ⟨WitegRow5849.rejected, WitegRow9209.rejected, WitegRow11621.rejected,
   WitegRow12097.rejected, True.intro⟩
theorem holesDone : RowProofs .sixHoles checkedHoles := ⟨WitegRow14449.rejected, True.intro⟩

set_option maxRecDepth 24000 in
theorem stage_counts :
    (remaining ordinaryRows checkedOrdinary).length = 845 ∧
    (remaining sixHoleRows checkedHoles).length = 72 := by decide +kernel

theorem closed_of_remaining
    (ordinary : RowProofs .ordinary (remaining ordinaryRows checkedOrdinary))
    (holes : RowProofs .sixHoles (remaining sixHoleRows checkedHoles)) : RowsClosed :=
  assemble (merge_checked ordinaryDone ordinary) (merge_checked holesDone holes)

#print axioms closed_of_remaining
end WitegRejectedCover
