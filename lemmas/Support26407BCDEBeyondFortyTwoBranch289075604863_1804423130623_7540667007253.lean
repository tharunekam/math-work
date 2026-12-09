prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_7540667007253
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7540667007253]) ++ [22539944026111]) ++ [758533312896223]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7540667007253]) ++ [22539944026111]) ++ [1125891048464383]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_2 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7540667007253]) ++ [22539944026111]) ++ [1183701573688687]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_3 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7540667007253]) ++ [22539944026111]) ++ [1309527737575843]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_4 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7540667007253]) ++ [22539944026111]) ++ [1442559254970367]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7540667007253]) ++ [22539944026111]) 2 := by
  apply Tree.branch (good := [758533312896223, 1125891048464383, 1183701573688687, 1309527737575843, 1442559254970367]) (divs := [2, 3, 5, 7, 11, 13, 17, 23, 113, 373, 1193, 1999, 19801]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact node_0_0
  · exact node_0_1
  · exact node_0_2
  · exact node_0_3
  · exact node_0_4

private theorem node_1 : Tree ((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7540667007253]) ++ [38912853942271]) 2 := by
  apply Tree.branch (good := []) (divs := [2, 3, 5, 7, 11, 17, 29, 31, 37, 53, 73, 1109, 65687]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2 : Tree ((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7540667007253]) ++ [47408399197531]) 2 := by
  apply Tree.branch (good := []) (divs := [2, 3, 5, 7, 11, 17, 29, 31, 37, 1109]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

theorem certified : Tree (((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7540667007253]) 3 := by
  apply Tree.branch (good := [22539944026111, 38912853942271, 47408399197531]) (divs := [2, 3, 5, 7, 11, 13, 17, 29, 31, 197, 251, 307, 1109, 194069, 263399]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_7540667007253
