prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167_4541118036991
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [4541118036991]) ++ [1804423130623]) ++ [38912853942271]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [4541118036991]) ++ [1804423130623]) 2 := by
  apply Tree.branch (good := [38912853942271]) (divs := [2, 3, 5, 7, 11, 251, 277, 307, 263399]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_0_0

theorem certified : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [4541118036991]) 3 := by
  apply Tree.branch (good := [1804423130623]) (divs := [2, 3, 5, 7, 11, 23, 31, 47, 59, 89, 113, 937, 13367, 70393, 72997]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_0

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167_4541118036991
