prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch4541118036991_7219829272063_9728213485567
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [7540667007253]) ++ [15185503975423]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [7540667007253]) ++ [22539944026111]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [7540667007253]) 2 := by
  apply Tree.branch (good := [15185503975423, 22539944026111]) (divs := [3, 5, 7, 13, 17, 31, 47, 59, 151, 197, 509, 1103, 263399, 525697]) (by decide +kernel) (by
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

private theorem node_1_0 : Tree (((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [9728213485567]) ++ [9728213485567]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_1 : Tree (((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [9728213485567]) ++ [12464273528383]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_2 : Tree (((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [9728213485567]) ++ [15185503975423]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [9728213485567]) 2 := by
  apply Tree.branch (good := [9728213485567, 12464273528383, 15185503975423]) (divs := [2, 3, 5, 7, 11, 13, 17, 23, 31, 47, 59, 131, 509, 525697]) (by decide +kernel) (by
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

private theorem node_2_0 : Tree (((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [12464273528383]) ++ [9728213485567]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2_1 : Tree (((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [12464273528383]) ++ [12464273528383]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2_2 : Tree (((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [12464273528383]) ++ [15185503975423]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2 : Tree ((((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) ++ [12464273528383]) 2 := by
  apply Tree.branch (good := [9728213485567, 12464273528383, 15185503975423]) (divs := [2, 3, 5, 7, 11, 17, 23, 47, 59, 131, 431, 509, 20333, 525697]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact node_2_0
  · exact node_2_1
  · exact node_2_2

theorem certified : Tree (((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) ++ [9728213485567]) 3 := by
  apply Tree.branch (good := [7540667007253, 9728213485567, 12464273528383]) (divs := [2, 3, 5, 7, 11, 17, 19, 23, 29, 37, 47, 59, 83, 89, 103, 131, 431, 509, 3929, 20333]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch4541118036991_7219829272063_9728213485567
