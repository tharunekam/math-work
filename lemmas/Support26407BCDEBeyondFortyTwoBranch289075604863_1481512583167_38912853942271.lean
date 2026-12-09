prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167_38912853942271
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) ++ [36990674177791]) ++ [231034880786431]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) ++ [36990674177791]) ++ [290631554367487]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) ++ [36990674177791]) 2 := by
  apply Tree.branch (good := [231034880786431, 290631554367487]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 37, 73, 79, 461, 751, 8171, 16007, 28181, 41213, 2188831]) (by decide +kernel) (by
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

private theorem node_1_0 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) ++ [38912853942271]) ++ [231034880786431]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_1 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) ++ [38912853942271]) ++ [290631554367487]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) ++ [38912853942271]) 2 := by
  apply Tree.branch (good := [231034880786431, 290631554367487]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 73, 83, 631, 28181, 41213, 2188831]) (by decide +kernel) (by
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

private theorem node_2_0 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) ++ [47408399197531]) ++ [94816798395061]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2_1 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) ++ [47408399197531]) ++ [115517268353023]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2_2 : Tree (((((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) ++ [47408399197531]) ++ [155651414044381]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2 : Tree ((((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) ++ [47408399197531]) 2 := by
  apply Tree.branch (good := [94816798395061, 115517268353023, 155651414044381]) (divs := [2, 3, 5, 7, 11, 13, 19, 29, 31, 73, 83, 1069, 1153, 2351, 9293, 65687, 700573]) (by decide +kernel) (by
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

theorem certified : Tree (((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) ++ [38912853942271]) 3 := by
  apply Tree.branch (good := [36990674177791, 38912853942271, 47408399197531]) (divs := [2, 3, 5, 7, 11, 13, 17, 29, 31, 37, 53, 307, 1087]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167_38912853942271
