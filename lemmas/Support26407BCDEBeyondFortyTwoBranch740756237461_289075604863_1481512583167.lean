prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch740756237461_289075604863_1481512583167
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [1481512583167]) ++ [1481512583167]) ++ [1481512583167]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [1481512583167]) ++ [1481512583167]) ++ [1804423130623]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [1481512583167]) ++ [1481512583167]) 2 := by
  apply Tree.branch (good := [1481512583167, 1804423130623]) (divs := [2, 3, 5, 7, 19, 23, 191, 197, 7333, 13367]) (by decide +kernel) (by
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

private theorem node_1_0 : Tree (((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [1481512583167]) ++ [1804423130623]) ++ [1481512583167]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [1481512583167]) ++ [1804423130623]) 2 := by
  apply Tree.branch (good := [1481512583167]) (divs := [2, 3, 5, 7, 13, 19, 23, 191, 197, 7333]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_1_0

theorem certified : Tree (((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [1481512583167]) 3 := by
  apply Tree.branch (good := [1481512583167, 1804423130623]) (divs := [2, 3, 5, 7, 13, 19, 23, 37, 47, 191, 197, 7333]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch740756237461_289075604863_1481512583167
