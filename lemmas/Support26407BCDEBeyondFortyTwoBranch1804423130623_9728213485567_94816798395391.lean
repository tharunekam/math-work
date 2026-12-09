prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_94816798395391
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) ++ [2368107526958191]) ++ [9893355113517247]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) ++ [2368107526958191]) ++ [12136550194610047]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_2 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) ++ [2368107526958191]) ++ [14786116035018751]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) ++ [2368107526958191]) 2 := by
  apply Tree.branch (good := [9893355113517247, 12136550194610047, 14786116035018751]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 23, 109, 2557, 2903, 6361, 55439, 2476283]) (by decide +kernel) (by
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

private theorem node_1_0 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) ++ [3696085698019327]) ++ [3696558092582911]) 1 := by
  apply Tree.branch (good := []) (divs := [2, 3, 7, 521, 58391]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) ++ [3696085698019327]) 2 := by
  apply Tree.branch (good := [3696558092582911]) (divs := [2, 3, 5, 7, 13, 17, 19, 23, 31, 37, 61, 89, 277, 643, 7013, 13523, 1545913]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_1_0

private theorem node_2_0 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) ++ [3696558092582911]) ++ [3696085698019327]) 1 := by
  apply Tree.branch (good := []) (divs := [2, 3, 7, 521, 58391]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2_1 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) ++ [3696558092582911]) ++ [3696558092582911]) 1 := by
  apply Tree.branch (good := []) (divs := [2, 3, 7, 521, 58391]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) ++ [3696558092582911]) 2 := by
  apply Tree.branch (good := [3696085698019327, 3696558092582911]) (divs := [2, 3, 5, 7, 13, 17, 19, 23, 31, 37, 61, 89, 277, 643, 7013, 13523, 1545913]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact node_2_0
  · exact node_2_1

theorem certified : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) 3 := by
  apply Tree.branch (good := [2368107526958191, 3696085698019327, 3696558092582911]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 37, 43, 61, 83, 89, 113, 277, 557, 643, 7057, 622103, 1545913]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_94816798395391
