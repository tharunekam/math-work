prelude

import L4Data4

import L4Data5

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def check4 : Nat × Nat → Bool := FastTree.cell join measure 4 12 NarrowData.row11 tree5

theorem okpart4x0 : part4x0.all check4 = true := by decide +kernel

theorem ok4 : front4.all check4 = true := by
  exact okpart4x0

#print axioms ok4

end PrimeWidth.NumericReplay4
