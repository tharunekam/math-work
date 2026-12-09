prelude
import Support26407BCDEBeyondThirtyNineBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondThirtyNineRow4541118036991
open Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def core : List Nat := enlarged 92594535421 ++ [4541118036991]
def candidates : List Nat := []
def divisors : List Nat := [2, 3, 5, 7, 11, 13, 19, 23, 29, 37, 47, 59, 83, 89, 103, 113, 2383, 70393]

/-- The smaller of two outside primes would have to occur in the indicated list. -/
theorem window : Support26407BCDEBeyondThirtyNineBox.Checked core candidates divisors := by
  constructor <;> decide +kernel

/-- The finite window for a second outside prime is impossible after every shortlisted candidate. -/
theorem extension {m : Nat} (hm : m ∈ candidates) :
    Support26407BCDEBeyondThirtyEightCriterion.Checked (core ++ [m]) := by
  exact False.elim (List.not_mem_nil hm)

#print axioms window
#print axioms extension
end Support26407BCDEBeyondThirtyNineRow4541118036991
