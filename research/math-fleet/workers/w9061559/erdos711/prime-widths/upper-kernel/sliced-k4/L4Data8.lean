prelude

import L4Base

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def part8x0 : List (Nat × Nat) := [(4, 0)]

def front8 : List (Nat × Nat) := part8x0

def tree8 : FastTree.Tree := (.node .empty (4, 0) .empty)

theorem tree8_cells : tree8.cells = front8 := by rfl

end PrimeWidth.NumericReplay4
