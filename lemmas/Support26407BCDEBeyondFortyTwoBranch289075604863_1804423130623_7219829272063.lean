prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_7219829272063
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0 : Tree ((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7219829272063]) ++ [38912853942271]) 2 := by
  apply Tree.branch (good := []) (divs := [2, 3, 5, 7, 11, 19, 31, 37, 53, 73, 1069, 1153, 2351, 65687, 700573]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_0 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7219829272063]) ++ [47408399197531]) ++ [94816798395061]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7219829272063]) ++ [47408399197531]) 2 := by
  apply Tree.branch (good := [94816798395061]) (divs := [2, 3, 5, 7, 11, 13, 17, 29, 31, 37, 53, 73, 65687]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_1_0

theorem certified : Tree (((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) ++ [7219829272063]) 3 := by
  apply Tree.branch (good := [38912853942271, 47408399197531]) (divs := [2, 3, 5, 7, 11, 13, 17, 29, 31, 37, 251, 194069]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_7219829272063
