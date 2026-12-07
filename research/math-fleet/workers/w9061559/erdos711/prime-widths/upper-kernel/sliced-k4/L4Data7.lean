prelude

import L4Base

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def part7x0 : List (Nat × Nat) := [(4, 0)]

def front7 : List (Nat × Nat) := part7x0

def tree7 : FastTree.Tree := (.node .empty (4, 0) .empty)

theorem tree7_cells : tree7.cells = front7 := by rfl

end PrimeWidth.NumericReplay4
