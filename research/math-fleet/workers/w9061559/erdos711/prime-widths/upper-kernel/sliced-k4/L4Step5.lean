prelude

import L4Data5

import L4Data6

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def check5 : Nat × Nat → Bool := FastTree.cell join measure 4 11 NarrowData.row13 tree6

theorem okpart5x0 : part5x0.all check5 = true := by decide +kernel

theorem ok5 : front5.all check5 = true := by
  exact okpart5x0

#print axioms ok5

end PrimeWidth.NumericReplay4
