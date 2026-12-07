prelude

import L4Base

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def part6x0 : List (Nat × Nat) := [(4, 0)]

def front6 : List (Nat × Nat) := part6x0

def tree6 : FastTree.Tree := (.node .empty (4, 0) .empty)

theorem tree6_cells : tree6.cells = front6 := by rfl

end PrimeWidth.NumericReplay4
