prelude
import Support26407BCDEBeyondFortyBox

namespace Support26407BCDEBeyondForty
open Support26407BCDEBeyondThirtyEightCriterion

/-- A finite certificate excluding remainders of at most k entries. A positive-depth
node proves that any least remaining prime is in a finite list, and supplies a node
of one smaller depth for every possible listed extension. -/
inductive Tree : List Nat → Nat → Prop where
  | stop {K : List Nat} (deficit : scaledNum K < scaledDen K) : Tree K 0
  | branch {K good divs : List Nat} {k : Nat} (deficit : scaledNum K < scaledDen K)
      (box : Support26407BCDEBeyondFortyBox.Checked K (k+1) good divs)
      (child : ∀ m ∈ good, Tree (K++[m]) k) : Tree K (k+1)

end Support26407BCDEBeyondForty
