import ParallelLabels

namespace W402.GraphDegreeCalibration
open W402.GrowthProgram

private def star : Board :=
  addEdge (addEdge (addEdge (addEdge ⟨21, 0⟩ 2 3) 2 4) 2 5) 2 6

theorem boundary_row :
    W402.ParallelDegrees.slot (W402.ParallelDegrees.counts (2^(22*20+20)) 21) 20 = 1 := by
  decide +kernel

theorem center : ParallelLabels.degree star (W402.ParallelDegrees.counts star.bits star.size) 2 = 4 := by
  decide +kernel

theorem label_sets :
    ParallelLabels.labels true star 2 = [7,8,9,10,11,12,13,14,15,16,17,18,19,20] ∧
      ParallelLabels.labels false star 2 = [7,8,9,10,11,12,13,14,15,16,17,18,19,20] := by
  decide +kernel

end W402.GraphDegreeCalibration

#print axioms W402.GraphDegreeCalibration.boundary_row
#print axioms W402.GraphDegreeCalibration.center
#print axioms W402.GraphDegreeCalibration.label_sets
