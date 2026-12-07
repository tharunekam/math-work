prelude

import L4Base

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def part5x0 : List (Nat × Nat) := [(4, 0)]

def front5 : List (Nat × Nat) := part5x0

def tree5 : FastTree.Tree := (.node .empty (4, 0) .empty)

theorem tree5_cells : tree5.cells = front5 := by rfl

end PrimeWidth.NumericReplay4
