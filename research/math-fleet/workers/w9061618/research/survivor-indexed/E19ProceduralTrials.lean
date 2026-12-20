import E19ProceduralPaint

namespace E19ProceduralTrials
open E19ProceduralCensus E19ProceduralPaint E19CensusAdvance E19CensusInduction

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def settled (depth : Nat) : Bool :=
  (List.range depth).all fun j => (bank j).all regular

theorem original {depth : Nat} (ok : settled depth = true) (rows : Family)
    (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = depth) :
    E19ProceduralCensus.Alternative (bank depth) rows := by
  apply E19ProceduralCensus.original (rows := rows) (k := depth) _ legal nd size
  intro j less p member
  exact List.all_eq_true.mp (List.all_eq_true.mp ok j (List.mem_range.mpr less)) p member

theorem first_counts :
    (bank 0).length = 1 ∧ (bank 1).length = 3 ∧ (bank 2).length = 12 ∧ (bank 3).length = 56 := by
  decide +kernel

theorem three_settled : settled 3 = true := by decide +kernel

theorem three (rows : Family) (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = 3) :
    E19ProceduralCensus.Alternative (bank 3) rows :=
  original three_settled rows legal nd size

end E19ProceduralTrials
#print axioms E19ProceduralTrials.original
#print axioms E19ProceduralTrials.first_counts
#print axioms E19ProceduralTrials.three_settled
#print axioms E19ProceduralTrials.three
