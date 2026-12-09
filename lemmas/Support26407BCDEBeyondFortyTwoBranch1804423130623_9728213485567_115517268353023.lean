prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_115517268353023
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [115517268353023]) ++ [485936091776383]) ++ [3696085698019327]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [115517268353023]) ++ [485936091776383]) ++ [3696558092582911]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [115517268353023]) ++ [485936091776383]) 2 := by
  apply Tree.branch (good := [3696085698019327, 3696558092582911]) (divs := [2, 3, 5, 7, 13, 19, 31, 37, 43, 61, 89, 277, 643, 3917, 7057, 1545913]) (by decide +kernel) (by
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

private theorem node_1 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [115517268353023]) ++ [1183701573688687]) 2 := by
  apply Tree.branch (good := []) (divs := [2, 3, 5, 7, 13, 17, 19, 23, 31, 73, 373, 1999, 3967, 8819, 19801]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

theorem certified : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [115517268353023]) 3 := by
  apply Tree.branch (good := [485936091776383, 1183701573688687]) (divs := [2, 3, 5, 7, 13, 17, 19, 23, 31, 37, 73, 113, 127, 277, 1999, 3229, 3967, 8819, 19801]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_115517268353023
