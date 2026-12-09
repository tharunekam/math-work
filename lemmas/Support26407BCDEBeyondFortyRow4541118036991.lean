prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyRow4541118036991
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

/-- All physically possible remainders of size at most three are excluded for the selected suppliers 92594535421 and 4541118036991. -/
theorem certified : Tree (enlarged 92594535421 ++ [4541118036991]) 3 := by
  apply Tree.branch (good := []) (divs := [2, 3, 5, 7, 11, 13, 19, 23, 29, 37, 47, 59, 83, 89, 103, 113, 2383, 70393]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

#print axioms certified
end Support26407BCDEBeyondFortyRow4541118036991
