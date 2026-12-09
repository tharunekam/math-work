prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_231034880786431
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [231034880786431]) ++ [231034880786431]) ++ [485936091776383]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [231034880786431]) ++ [231034880786431]) ++ [758533312896223]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [231034880786431]) ++ [231034880786431]) 2 := by
  apply Tree.branch (good := [485936091776383, 758533312896223]) (divs := [2, 3, 5, 7, 13, 17, 19, 23, 31, 37, 73, 113, 127, 277, 3229]) (by decide +kernel) (by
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

private theorem node_1_0 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [231034880786431]) ++ [290631554367487]) ++ [485936091776383]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [231034880786431]) ++ [290631554367487]) 2 := by
  apply Tree.branch (good := [485936091776383]) (divs := [2, 3, 5, 7, 13, 29, 31, 37, 61, 79, 101, 113, 127, 277, 3229, 16007, 17827, 28181]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_1_0

theorem certified : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [231034880786431]) 3 := by
  apply Tree.branch (good := [231034880786431, 290631554367487]) (divs := [2, 3, 5, 7, 11, 13, 19, 29, 31, 37, 61, 73, 79, 83, 101, 631, 1279, 2143, 3083, 9293, 16007, 17827, 28181, 33487, 41213, 1132177, 2188831]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_231034880786431
