prelude

import L4Data8

import L4Data9

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def check8 : Nat × Nat → Bool := FastTree.cell join measure 4 8 NarrowData.row23 tree9

theorem okpart8x0 : part8x0.all check8 = true := by decide +kernel

theorem ok8 : front8.all check8 = true := by
  exact okpart8x0

#print axioms ok8

end PrimeWidth.NumericReplay4
