prelude
import PeriodTwoDefect
import Init.Data.Nat.Bitwise

namespace Rule30DefectCycles
open Rule30PeriodTwoDefect (tick bit)

def ringStep (width row : Nat) : Nat :=
  (List.range width).foldl (fun result i =>
    if tick (row.testBit ((i+width-1)%width)) (row.testBit i)
        (row.testBit ((i+1)%width)) then result+2^i else result) 0

def cycleCheck (width : Nat) (rows : List Nat) : Bool :=
  (List.range rows.length).all (fun t =>
    ringStep width rows[t]! == rows[(t+1)%rows.length]!)

def defectCount (width site : Nat) (rows : List Nat) : Nat :=
  rows.foldl (fun n row =>
    n + bit (row.testBit ((site+width-2)%width) ^^ row.testBit site)) 0

def colorCount (site : Nat) (color : Bool) (rows : List Nat) : Nat :=
  rows.foldl (fun n row => n + bit (row.testBit site == color)) 0

def seven : List Nat := [1,67,100,63]
def fifteen : List Nat := [381,17157,25996,15575,1873,18779,32584]

/-- A genuine spatially periodic orbit attains the factor three in the
inequality using the white center count. -/
theorem exact_white_cycle :
    cycleCheck 7 seven = true ∧ defectCount 7 0 seven = 3 ∧
      colorCount 0 false seven = 1 := by decide

/-- A different genuine finite ring attains the factor three for black. -/
theorem exact_black_cycle :
    cycleCheck 15 fifteen = true ∧ defectCount 15 5 fifteen = 3 ∧
      colorCount 5 true fifteen = 1 := by decide

end Rule30DefectCycles
#print axioms Rule30DefectCycles.exact_white_cycle
#print axioms Rule30DefectCycles.exact_black_cycle
