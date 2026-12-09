prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch451236451261_370378118731_1804423130623
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [370378118731]) ++ [1804423130623]) ++ [740756237461]) ++ [7219829272063]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [370378118731]) ++ [1804423130623]) ++ [740756237461]) ++ [7540667007253]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 225618225631 ++ [451236451261]) ++ [370378118731]) ++ [1804423130623]) ++ [740756237461]) 2 := by
  apply Tree.branch (good := [7219829272063, 7540667007253]) (divs := [2, 3, 5, 7, 13, 17, 19, 29, 83, 89, 103, 113, 431, 3929, 125029]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact node_0_0
  · exact node_0_1

private theorem node_1_0 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [370378118731]) ++ [1804423130623]) ++ [1481512583167]) ++ [1481512583167]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 225618225631 ++ [451236451261]) ++ [370378118731]) ++ [1804423130623]) ++ [1481512583167]) 2 := by
  apply Tree.branch (good := [1481512583167]) (divs := [2, 3, 5, 7, 13, 19, 23, 191, 7333, 13367]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_1_0

theorem certified : Tree (((enlarged 225618225631 ++ [451236451261]) ++ [370378118731]) ++ [1804423130623]) 3 := by
  apply Tree.branch (good := [740756237461, 1481512583167]) (divs := [2, 3, 5, 7, 13, 19, 23, 37, 47, 71, 191, 7333]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact node_0
  · exact node_1

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch451236451261_370378118731_1804423130623
