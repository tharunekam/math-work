prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_9728213485567
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [9728213485567]) ++ [36990674177791]) ++ [115517268353023]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [9728213485567]) ++ [36990674177791]) ++ [155651414044381]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [9728213485567]) ++ [36990674177791]) 2 := by
  apply Tree.branch (good := [115517268353023, 155651414044381]) (divs := [2, 3, 5, 7, 11, 13, 19, 29, 31, 53, 73, 137, 1069, 1153, 2351, 9293, 65687, 700573]) (by decide +kernel) (by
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

private theorem node_1_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [9728213485567]) ++ [38912853942271]) ++ [115517268353023]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [9728213485567]) ++ [38912853942271]) 2 := by
  apply Tree.branch (good := [115517268353023]) (divs := [2, 3, 5, 7, 11, 13, 19, 29, 31, 37, 53, 73, 137, 1069, 1153, 2351, 9293, 65687, 700573]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_1_0

theorem certified : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [9728213485567]) 3 := by
  apply Tree.branch (good := [36990674177791, 38912853942271]) (divs := [2, 3, 5, 7, 11, 17, 29, 31, 37, 251, 307, 194069]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_9728213485567
