prelude
import FactorChoiceChecker

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace OeisA67599Research

/-- Every positive even exponent under the uniform bound, plus omission. -/
def squareFactorChoices (p : Nat) : List FactorBlock :=
  ⟨0, 0, 1, 1⟩ :: ((List.range 34).filter (fun e => decide (2 ≤ e ∧ e%2=0))).map
    (fun e => ⟨p, e, if p<10 then 10 else 100, if e<10 then 10 else 100⟩)

/-- All allowed odd-prime blocks in ascending order. -/
def squareTailRows : List FactorChoiceRow :=
  [⟨squareFactorChoices 3, 100, 9⟩,
   ⟨squareFactorChoices 5, 4, 1⟩,
   ⟨squareFactorChoices 7, 100, 49⟩,
   ⟨squareFactorChoices 11, 1000, 121⟩,
   ⟨squareFactorChoices 13, 1000, 169⟩,
   ⟨squareFactorChoices 17, 1000, 289⟩,
   ⟨squareFactorChoices 19, 1000, 361⟩,
   ⟨squareFactorChoices 23, 1000, 529⟩,
   ⟨squareFactorChoices 29, 1000, 841⟩,
   ⟨squareFactorChoices 31, 1000, 961⟩,
   ⟨squareFactorChoices 37, 1, 1⟩]

theorem square_tail_rows_valid : validChoiceRows squareTailRows=true := by
  decide +kernel

end OeisA67599Research
