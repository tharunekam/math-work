prelude

import L4Base

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def part9x0 : List (Nat × Nat) := [(4, 0)]

def front9 : List (Nat × Nat) := part9x0

def tree9 : FastTree.Tree := (.node .empty (4, 0) .empty)

theorem tree9_cells : tree9.cells = front9 := by rfl

end PrimeWidth.NumericReplay4
