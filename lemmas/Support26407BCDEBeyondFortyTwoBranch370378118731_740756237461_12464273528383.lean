prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_12464273528383
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [12464273528383]) ++ [22539944026111]) 2 := by
  apply Tree.branch (good := []) (divs := [2, 3, 5, 7, 11, 13, 17, 29, 31, 37, 53, 73, 65687, 86297]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [12464273528383]) ++ [36990674177791]) ++ [38912853942271]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [12464273528383]) ++ [36990674177791]) 2 := by
  apply Tree.branch (good := [38912853942271]) (divs := [2, 3, 5, 7, 29, 31, 251, 307, 194069]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_1_0

private theorem node_2_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [12464273528383]) ++ [38912853942271]) ++ [36990674177791]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2_1 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [12464273528383]) ++ [38912853942271]) ++ [38912853942271]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [12464273528383]) ++ [38912853942271]) 2 := by
  apply Tree.branch (good := [36990674177791, 38912853942271]) (divs := [2, 3, 5, 7, 29, 31, 251, 307, 194069]) (by decide +kernel) (by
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

theorem certified : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [12464273528383]) 3 := by
  apply Tree.branch (good := [22539944026111, 36990674177791, 38912853942271]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 197, 251, 307, 194069, 263399]) (by decide +kernel) (by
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
end Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_12464273528383
