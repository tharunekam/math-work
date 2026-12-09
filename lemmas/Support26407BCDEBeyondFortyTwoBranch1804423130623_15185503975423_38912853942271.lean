prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch1804423130623_15185503975423_38912853942271
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [15185503975423]) ++ [38912853942271]) ++ [94816798395391]) ++ [115517268353023]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [15185503975423]) ++ [38912853942271]) ++ [94816798395391]) 2 := by
  apply Tree.branch (good := [115517268353023]) (divs := [2, 3, 5, 7, 19, 29, 31, 53, 61, 73, 1069, 1153, 2351, 9293, 700573]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_0_0

private theorem node_1_0 : Tree (((((enlarged 92594535421 ++ [1804423130623]) ++ [15185503975423]) ++ [38912853942271]) ++ [115517268353023]) ++ [94816798395391]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 92594535421 ++ [1804423130623]) ++ [15185503975423]) ++ [38912853942271]) ++ [115517268353023]) 2 := by
  apply Tree.branch (good := [94816798395391]) (divs := [2, 3, 5, 7, 19, 31, 37, 53, 61, 73, 89, 1069, 1153, 2351, 700573]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_1_0

theorem certified : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [15185503975423]) ++ [38912853942271]) 3 := by
  apply Tree.branch (good := [94816798395391, 115517268353023]) (divs := [2, 3, 5, 7, 11, 17, 19, 29, 31, 37, 41, 53, 61, 73, 89, 1069, 1153, 700573]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch1804423130623_15185503975423_38912853942271
