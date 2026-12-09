prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyRow370378118731
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [7219829272063]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [7540667007253]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_2 : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [9728213485567]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_3 : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) ++ [12464273528383]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) 2 := by
  apply Tree.branch (good := [7219829272063, 7540667007253, 9728213485567, 12464273528383]) (divs := [2, 3, 5, 7, 11, 17, 19, 23, 47, 113, 431, 3929]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact node_0_0
  · exact node_0_1
  · exact node_0_2
  · exact node_0_3

private theorem node_1_0 : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1481512583167]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_1 : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) ++ [1804423130623]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) 2 := by
  apply Tree.branch (good := [1481512583167, 1804423130623]) (divs := [2, 3, 5, 7, 11, 19, 23, 59, 191, 13367]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact node_1_0
  · exact node_1_1

private theorem node_2_0 : Tree (((enlarged 137437872127 ++ [370378118731]) ++ [1804423130623]) ++ [1481512583167]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2 : Tree ((enlarged 137437872127 ++ [370378118731]) ++ [1804423130623]) 2 := by
  apply Tree.branch (good := [1481512583167]) (divs := [2, 3, 5, 7, 13, 19, 23, 191, 7333]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_2_0

/-- All physically possible remainders of size at most three are excluded for the selected suppliers 137437872127 and 370378118731. -/
theorem certified : Tree (enlarged 137437872127 ++ [370378118731]) 3 := by
  apply Tree.branch (good := [740756237461, 1481512583167, 1804423130623]) (divs := [2, 3, 5, 7, 13, 19, 23, 37, 47, 191, 7333]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact node_0
  · exact node_1
  · exact node_2

#print axioms certified
end Support26407BCDEBeyondFortyRow370378118731
