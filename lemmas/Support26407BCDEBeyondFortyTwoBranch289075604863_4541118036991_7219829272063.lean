prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch289075604863_4541118036991_7219829272063
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0 : Tree ((((enlarged 137437872127 ++ [289075604863]) ++ [4541118036991]) ++ [7219829272063]) ++ [7540667007253]) 2 := by
  apply Tree.branch (good := []) (divs := [2, 3, 5, 7, 13, 19, 23, 31, 83, 89, 103, 113, 3929]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

theorem certified : Tree (((enlarged 137437872127 ++ [289075604863]) ++ [4541118036991]) ++ [7219829272063]) 3 := by
  apply Tree.branch (good := [7540667007253]) (divs := [2, 3, 5, 7, 13, 19, 23, 29, 31, 47, 83, 89, 103, 113, 3929, 70393]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch289075604863_4541118036991_7219829272063
