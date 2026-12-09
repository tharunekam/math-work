prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167_1481512583167
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [7219829272063]) 2 := by
  apply Tree.branch (good := []) (divs := [2, 3, 5, 7, 11, 13, 37, 79, 127, 241, 277, 751, 8171, 16007, 28181, 2188831]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [7540667007253]) ++ [115517268353023]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_1 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [7540667007253]) ++ [155651414044381]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [7540667007253]) 2 := by
  apply Tree.branch (good := [115517268353023, 155651414044381]) (divs := [2, 3, 5, 7, 11, 13, 19, 29, 37, 83, 631, 1069, 1153, 2351, 9293]) (by decide +kernel) (by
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

private theorem node_2_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [9728213485567]) ++ [36990674177791]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2_1 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [9728213485567]) ++ [38912853942271]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [9728213485567]) 2 := by
  apply Tree.branch (good := [36990674177791, 38912853942271]) (divs := [3, 5, 7, 29, 31, 251, 307, 1087, 194069]) (by decide +kernel) (by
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

private theorem node_3_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [11852099799391]) ++ [22539944026111]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_3 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [11852099799391]) 2 := by
  apply Tree.branch (good := [22539944026111]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 197, 251, 194069, 263399]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_3_0

private theorem node_4_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [12464273528383]) ++ [22539944026111]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_4 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [12464273528383]) 2 := by
  apply Tree.branch (good := [22539944026111]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 197, 251, 194069, 263399]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_4_0

private theorem node_5_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [15185503975423]) ++ [22539944026111]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_5 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) ++ [15185503975423]) 2 := by
  apply Tree.branch (good := [22539944026111]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 29, 47, 59, 197, 263399]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_5_0

theorem certified : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) 3 := by
  apply Tree.branch (good := [7219829272063, 7540667007253, 9728213485567, 11852099799391, 12464273528383, 15185503975423]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 23, 47, 59, 113, 431, 3929]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_0
  · exact node_1
  · exact node_2
  · exact node_3
  · exact node_4
  · exact node_5

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167_1481512583167
