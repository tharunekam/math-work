prelude
import DefectCycles

namespace Rule30DefectCycles
open Rule30PeriodTwoDefect (bit)

def flipCount (site : Nat) (rows : List Nat) : Nat :=
  (List.range rows.length).foldl (fun n j =>
    n+bit (rows[j]!.testBit site ^^ rows[(j+1)%rows.length]!.testBit site)) 0

/-- All three universal flip/mismatch factors are realized by different
sites of this same authentic 7-cell orbit. -/
theorem sharp_flip_ratios :
    cycleCheck 7 seven = true ∧ defectCount 7 0 seven = 3 ∧
    flipCount 0 seven = 2 ∧ defectCount 7 1 seven = 2 ∧
    flipCount 1 seven = 4 ∧ flipCount 2 seven = 2 := by decide

end Rule30DefectCycles
#print axioms Rule30DefectCycles.sharp_flip_ratios
