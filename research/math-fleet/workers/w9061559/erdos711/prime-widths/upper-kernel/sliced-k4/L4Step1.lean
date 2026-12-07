prelude

import L4Data1

import L4Data2

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def check1 : Nat × Nat → Bool := FastTree.cell join measure 4 15 NarrowData.row3 tree2

theorem okpart1x0 : part1x0.all check1 = true := by decide +kernel

theorem ok1 : front1.all check1 = true := by
  exact okpart1x0

#print axioms ok1

end PrimeWidth.NumericReplay4
