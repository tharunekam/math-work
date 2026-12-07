prelude

import L4Data7

import L4Data8

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def check7 : Nat × Nat → Bool := FastTree.cell join measure 4 9 NarrowData.row19 tree8

theorem okpart7x0 : part7x0.all check7 = true := by decide +kernel

theorem ok7 : front7.all check7 = true := by
  exact okpart7x0

#print axioms ok7

end PrimeWidth.NumericReplay4
