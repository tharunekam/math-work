prelude

import L4Data0

import L4Data1

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def check0 : Nat × Nat → Bool := FastTree.cell join measure 4 16 NarrowData.row2 tree1

theorem okpart0x0 : part0x0.all check0 = true := by decide +kernel

theorem ok0 : front0.all check0 = true := by
  exact okpart0x0

#print axioms ok0

end PrimeWidth.NumericReplay4
