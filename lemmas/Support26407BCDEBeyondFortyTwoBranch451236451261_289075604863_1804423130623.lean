prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch451236451261_289075604863_1804423130623
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1804423130623]) ++ [1481512583167]) ++ [9728213485567]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1804423130623]) ++ [1481512583167]) ++ [12464273528383]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_2 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1804423130623]) ++ [1481512583167]) ++ [15185503975423]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1804423130623]) ++ [1481512583167]) 2 := by
  apply Tree.branch (good := [9728213485567, 12464273528383, 15185503975423]) (divs := [2, 3, 5, 7, 13, 17, 23, 59, 431]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact node_0_0
  · exact node_0_1
  · exact node_0_2

theorem certified : Tree (((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1804423130623]) 3 := by
  apply Tree.branch (good := [1481512583167]) (divs := [2, 3, 5, 7, 17, 19, 23, 47, 59, 113, 191, 13367, 70393]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch451236451261_289075604863_1804423130623
