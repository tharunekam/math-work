prelude

import L4Base

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def part4x0 : List (Nat × Nat) := [(4, 0)]

def front4 : List (Nat × Nat) := part4x0

def tree4 : FastTree.Tree := (.node .empty (4, 0) .empty)

theorem tree4_cells : tree4.cells = front4 := by rfl

end PrimeWidth.NumericReplay4
