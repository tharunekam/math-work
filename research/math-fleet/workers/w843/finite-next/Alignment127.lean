prelude
import Transport

/-! Concrete site and residue maps for the complete cutoff-127 residue partition. -/

namespace Fleet687.Alignment127

open Fleet687.Weighted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def spec : Spec := ⟨[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127], 354, 7⟩

/-- All sites and residue classes for source 13 and target 00. -/
theorem transfer_13_00 : TransportOK spec [(5, 3), (3, 1), (2, 0)] [(5, 0), (3, 0), (2, 0)]
    (fun n => n + 2) (fun p r => r + p - 2 % p) = true := by decide +kernel

#print axioms transfer_13_00

/-- All sites and residue classes for source 01 and target 03. -/
theorem transfer_01_03 : TransportOK spec [(5, 1), (3, 0), (2, 0)] [(5, 3), (3, 0), (2, 0)]
    (fun n => 354 - n) (fun p r => 354 + p - r) = true := by decide +kernel

#print axioms transfer_01_03

/-- All sites and residue classes for source 13 and target 04. -/
theorem transfer_13_04 : TransportOK spec [(5, 3), (3, 1), (2, 0)] [(5, 4), (3, 0), (2, 0)]
    (fun n => n - 4) (fun _p r => r + 4) = true := by decide +kernel

#print axioms transfer_13_04

/-- All sites and residue classes for source 10 and target 11. -/
theorem transfer_10_11 : TransportOK spec [(5, 0), (3, 1), (2, 0)] [(5, 1), (3, 1), (2, 0)]
    (fun n => 356 - n) (fun p r => 356 + p - r) = true := by decide +kernel

#print axioms transfer_10_11

/-- All sites and residue classes for source 01 and target 12. -/
theorem transfer_01_12 : TransportOK spec [(5, 1), (3, 0), (2, 0)] [(5, 2), (3, 1), (2, 0)]
    (fun n => 358 - n) (fun p r => 358 + p - r) = true := by decide +kernel

#print axioms transfer_01_12

/-- All sites and residue classes for source 01 and target 14. -/
theorem transfer_01_14 : TransportOK spec [(5, 1), (3, 0), (2, 0)] [(5, 4), (3, 1), (2, 0)]
    (fun n => n - 2) (fun _p r => r + 2) = true := by decide +kernel

#print axioms transfer_01_14

/-- All sites and residue classes for source 01 and target 20. -/
theorem transfer_01_20 : TransportOK spec [(5, 1), (3, 0), (2, 0)] [(5, 0), (3, 2), (2, 0)]
    (fun n => 356 - n) (fun p r => 356 + p - r) = true := by decide +kernel

#print axioms transfer_01_20

/-- All sites and residue classes for source 13 and target 21. -/
theorem transfer_13_21 : TransportOK spec [(5, 3), (3, 1), (2, 0)] [(5, 1), (3, 2), (2, 0)]
    (fun n => n - 2) (fun _p r => r + 2) = true := by decide +kernel

#print axioms transfer_13_21

/-- All sites and residue classes for source 01 and target 22. -/
theorem transfer_01_22 : TransportOK spec [(5, 1), (3, 0), (2, 0)] [(5, 2), (3, 2), (2, 0)]
    (fun n => n - 4) (fun _p r => r + 4) = true := by decide +kernel

#print axioms transfer_01_22

/-- All sites and residue classes for source 10 and target 23. -/
theorem transfer_10_23 : TransportOK spec [(5, 0), (3, 1), (2, 0)] [(5, 3), (3, 2), (2, 0)]
    (fun n => n - 2) (fun _p r => r + 2) = true := by decide +kernel

#print axioms transfer_10_23

/-- All sites and residue classes for source 10 and target 24. -/
theorem transfer_10_24 : TransportOK spec [(5, 0), (3, 1), (2, 0)] [(5, 4), (3, 2), (2, 0)]
    (fun n => 354 - n) (fun p r => 354 + p - r) = true := by decide +kernel

#print axioms transfer_10_24

end Fleet687.Alignment127
