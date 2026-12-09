prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch451236451261_289075604863_1481512583167
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1481512583167]) ++ [1481512583167]) ++ [115517268353023]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1481512583167]) ++ [1481512583167]) ++ [155651414044381]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1481512583167]) ++ [1481512583167]) 2 := by
  apply Tree.branch (good := [115517268353023, 155651414044381]) (divs := [2, 3, 5, 7, 11, 13, 19, 29, 83, 1069, 1153, 2351, 9293, 65687, 700573]) (by decide +kernel) (by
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

private theorem node_1_0 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1481512583167]) ++ [1804423130623]) ++ [9728213485567]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_1 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1481512583167]) ++ [1804423130623]) ++ [12464273528383]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_2 : Tree (((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1481512583167]) ++ [1804423130623]) ++ [15185503975423]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1481512583167]) ++ [1804423130623]) 2 := by
  apply Tree.branch (good := [9728213485567, 12464273528383, 15185503975423]) (divs := [2, 3, 5, 7, 13, 17, 23, 59, 431]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact node_1_0
  · exact node_1_1
  · exact node_1_2

theorem certified : Tree (((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) ++ [1481512583167]) 3 := by
  apply Tree.branch (good := [1481512583167, 1804423130623]) (divs := [2, 3, 5, 7, 11, 17, 23, 47, 59, 113, 191, 937, 13367, 70393]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch451236451261_289075604863_1481512583167
