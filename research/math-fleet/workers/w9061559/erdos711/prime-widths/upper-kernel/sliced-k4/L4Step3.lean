prelude

import L4Data3

import L4Data4

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def check3 : Nat × Nat → Bool := FastTree.cell join measure 4 13 NarrowData.row7 tree4

theorem okpart3x0 : part3x0.all check3 = true := by decide +kernel

theorem ok3 : front3.all check3 = true := by
  exact okpart3x0

#print axioms ok3

end PrimeWidth.NumericReplay4
