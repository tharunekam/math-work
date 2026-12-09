prelude
import Support26407BCDEBeyondThirtyNineBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondThirtyNineRow1804423130623
open Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

def core : List Nat := enlarged 92594535421 ++ [1804423130623]
def candidates : List Nat := [9728213485567, 12464273528383, 15185503975423, 22539944026111]
def divisors : List Nat := [2, 3, 5, 7, 13, 17, 19, 23, 31, 47, 59, 131, 151, 197, 431, 509, 20333, 263399, 525697]

/-- The smaller of two outside primes would have to occur in the indicated list. -/
theorem window : Support26407BCDEBeyondThirtyNineBox.Checked core candidates divisors := by
  constructor <;> decide +kernel

/-- The finite window for a second outside prime is impossible after every shortlisted candidate. -/
theorem extension {m : Nat} (hm : m ∈ candidates) :
    Support26407BCDEBeyondThirtyEightCriterion.Checked (core ++ [m]) := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> constructor <;> decide +kernel

#print axioms window
#print axioms extension
end Support26407BCDEBeyondThirtyNineRow1804423130623
