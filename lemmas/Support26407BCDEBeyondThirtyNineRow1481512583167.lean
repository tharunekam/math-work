prelude
import Support26407BCDEBeyondThirtyNineBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondThirtyNineRow1481512583167
open Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def core : List Nat := enlarged 225618225631 ++ [1481512583167]
def candidates : List Nat := [289075604863, 370378118731, 451236451261]
def divisors : List Nat := [2, 3, 5, 7, 17, 31, 41, 139, 251, 337, 4813, 37309, 52051, 172561]

/-- The smaller of two outside primes would have to occur in the indicated list. -/
theorem window : Support26407BCDEBeyondThirtyNineBox.Checked core candidates divisors := by
  constructor <;> decide +kernel

/-- The finite window for a second outside prime is impossible after every shortlisted candidate. -/
theorem extension {m : Nat} (hm : m ∈ candidates) :
    Support26407BCDEBeyondThirtyEightCriterion.Checked (core ++ [m]) := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> constructor <;> decide +kernel

#print axioms window
#print axioms extension
end Support26407BCDEBeyondThirtyNineRow1481512583167
