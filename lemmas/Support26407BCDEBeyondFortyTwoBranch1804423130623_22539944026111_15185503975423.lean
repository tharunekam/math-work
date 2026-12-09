prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch1804423130623_22539944026111_15185503975423
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [22539944026111]) ++ [15185503975423]) ++ [290631554367487]) 2 := by
  apply Tree.branch (good := []) (divs := [2, 3, 5, 7, 13, 19, 23, 31, 37, 89, 277, 643, 4787, 7013, 13523, 1545913]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_0 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [22539944026111]) ++ [15185503975423]) ++ [485936091776383]) ++ [758533312896223]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_1 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [22539944026111]) ++ [15185503975423]) ++ [485936091776383]) ++ [1183701573688687]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [22539944026111]) ++ [15185503975423]) ++ [485936091776383]) 2 := by
  apply Tree.branch (good := [758533312896223, 1183701573688687]) (divs := [2, 3, 5, 7, 17, 19, 23, 31, 73, 1999, 3967, 19801]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact node_1_0
  · exact node_1_1

private theorem node_2_0 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [22539944026111]) ++ [15185503975423]) ++ [758533312896223]) ++ [485936091776383]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [22539944026111]) ++ [15185503975423]) ++ [758533312896223]) 2 := by
  apply Tree.branch (good := [485936091776383]) (divs := [2, 3, 5, 7, 13, 17, 19, 31, 37, 73, 127, 277, 3229]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_2_0

theorem certified : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [22539944026111]) ++ [15185503975423]) 3 := by
  apply Tree.branch (good := [290631554367487, 485936091776383, 758533312896223]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 31, 37, 61, 73, 79, 101, 127, 277, 1279, 3229, 17827, 1132177, 2188831]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact node_0
  · exact node_1
  · exact node_2

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch1804423130623_22539944026111_15185503975423
