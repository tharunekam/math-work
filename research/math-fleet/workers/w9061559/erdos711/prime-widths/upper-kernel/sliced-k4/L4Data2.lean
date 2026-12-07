prelude

import L4Base

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def part2x0 : List (Nat × Nat) := [(4, 0)]

def front2 : List (Nat × Nat) := part2x0

def tree2 : FastTree.Tree := (.node .empty (4, 0) .empty)

theorem tree2_cells : tree2.cells = front2 := by rfl

end PrimeWidth.NumericReplay4
