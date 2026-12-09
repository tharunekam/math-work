prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_7219829272063
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [7219829272063]) ++ [379267193580031]) ++ [1309527737575843]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [7219829272063]) ++ [379267193580031]) ++ [1442559254970367]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_2 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [7219829272063]) ++ [379267193580031]) ++ [1943744487578623]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_3 : Tree (((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [7219829272063]) ++ [379267193580031]) ++ [2368107526958191]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [7219829272063]) ++ [379267193580031]) 2 := by
  apply Tree.branch (good := [1309527737575843, 1442559254970367, 1943744487578623, 2368107526958191]) (divs := [3, 5, 7, 11, 19, 23, 61, 97, 557, 599, 622103]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact node_0_0
  · exact node_0_1
  · exact node_0_2
  · exact node_0_3

theorem certified : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [7219829272063]) 3 := by
  apply Tree.branch (good := [379267193580031]) (divs := [2, 3, 5, 7, 11, 13, 17, 23, 31, 37, 79, 113, 127, 241, 277, 751, 8171, 16007, 28181, 59539, 2188831]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_0

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_7219829272063
