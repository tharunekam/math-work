prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch740756237461_289075604863_451236451261
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [115517268353023]) ++ [1309527737575843]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [115517268353023]) 2 := by
  apply Tree.branch (good := [1309527737575843]) (divs := [2, 3, 5, 7, 11, 13, 17, 23, 31, 373, 1019, 1997, 1999, 8819, 19801]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_0_0

private theorem node_1_0 : Tree (((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [155651414044381]) ++ [290631554367487]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_1 : Tree (((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [155651414044381]) ++ [379267193580031]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [155651414044381]) 2 := by
  apply Tree.branch (good := [290631554367487, 379267193580031]) (divs := [2, 3, 5, 7, 11, 13, 19, 37, 43, 79, 277, 16007, 28181, 2188831]) (by decide +kernel) (by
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

private theorem node_2_0 : Tree (((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [231034880786431]) ++ [231034880786431]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2_1 : Tree (((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [231034880786431]) ++ [290631554367487]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2 : Tree ((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [231034880786431]) 2 := by
  apply Tree.branch (good := [231034880786431, 290631554367487]) (divs := [2, 3, 5, 7, 11, 13, 19, 73, 83, 631, 28181, 41213, 2188831]) (by decide +kernel) (by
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

private theorem node_3_0 : Tree (((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [290631554367487]) ++ [155651414044381]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_3_1 : Tree (((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [290631554367487]) ++ [231034880786431]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_3 : Tree ((((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) ++ [290631554367487]) 2 := by
  apply Tree.branch (good := [155651414044381, 231034880786431]) (divs := [2, 3, 5, 7, 11, 13, 19, 73, 83, 631, 41213, 2188831]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact node_3_0
  · exact node_3_1

theorem certified : Tree (((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) ++ [451236451261]) 3 := by
  apply Tree.branch (good := [115517268353023, 155651414044381, 231034880786431, 290631554367487]) (divs := [2, 3, 5, 7, 11, 13, 19, 29, 73, 83, 137, 631, 1069, 1153, 2351, 9293, 41213, 65687, 700573, 2188831]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact node_0
  · exact node_1
  · exact node_2
  · exact node_3

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch740756237461_289075604863_451236451261
