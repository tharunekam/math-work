prelude

import L4Base

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def part1x0 : List (Nat × Nat) := [(4, 0)]

def front1 : List (Nat × Nat) := part1x0

def tree1 : FastTree.Tree := (.node .empty (4, 0) .empty)

theorem tree1_cells : tree1.cells = front1 := by rfl

end PrimeWidth.NumericReplay4
