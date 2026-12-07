prelude

import L4Data2

import L4Data3

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def check2 : Nat × Nat → Bool := FastTree.cell join measure 4 14 NarrowData.row5 tree3

theorem okpart2x0 : part2x0.all check2 = true := by decide +kernel

theorem ok2 : front2.all check2 = true := by
  exact okpart2x0

#print axioms ok2

end PrimeWidth.NumericReplay4
