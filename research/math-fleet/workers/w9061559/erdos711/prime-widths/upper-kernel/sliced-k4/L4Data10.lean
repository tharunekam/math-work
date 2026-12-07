prelude

import L4Base

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

def part10x0 : List (Nat × Nat) := [(4, 0), (3, 4835703287465715970342912), (3, 9671406574931431940685824), (3, 19342813149862863881371648)]

def part10x1 : List (Nat × Nat) := [(3, 38685626299725727762743296), (3, 77371252599451455525486592)]

def front10 : List (Nat × Nat) := part10x0 ++ part10x1

def tree10 : FastTree.Tree := (.node (.node (.node .empty (4, 0) .empty) (3, 4835703287465715970342912) (.node .empty (3, 9671406574931431940685824) .empty)) (3, 19342813149862863881371648) (.node (.node .empty (3, 38685626299725727762743296) .empty) (3, 77371252599451455525486592) .empty))

theorem tree10_cells : tree10.cells = front10 := by rfl

end PrimeWidth.NumericReplay4
