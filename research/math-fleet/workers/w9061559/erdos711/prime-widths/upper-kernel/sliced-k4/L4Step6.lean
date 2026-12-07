prelude

import L4Data6

import L4Data7

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def check6 : Nat × Nat → Bool := FastTree.cell join measure 4 10 NarrowData.row17 tree7

theorem okpart6x0 : part6x0.all check6 = true := by decide +kernel

theorem ok6 : front6.all check6 = true := by
  exact okpart6x0

#print axioms ok6

end PrimeWidth.NumericReplay4
