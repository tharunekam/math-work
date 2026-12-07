import SixCaseCore

namespace Erdos132.SixPacking.Bank
open Erdos132.ReflectedPattern (Certificate digit)

/-- Every numbered hue is witnessed on an actual upper-triangular edge. -/
def observes (n word : Nat) : Bool :=
  (List.range 6).all fun hue =>
    (List.range n).any fun i => (List.range n).any fun j =>
      decide (i < j ∧ digit n word i j % 6 = hue)

def pageChecked (n : Nat) (rows : List Certificate) : Bool :=
  rows.all fun s => caseChecked n 6 s && observes n s.word

end Erdos132.SixPacking.Bank
