prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyRow451236451261
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0 : Tree ((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) 2 := by
  apply Tree.branch (good := []) (divs := [3, 5, 7, 13, 19, 23, 47, 71, 7333]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1_0 : Tree (((enlarged 225618225631 ++ [451236451261]) ++ [370378118731]) ++ [740756237461]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((enlarged 225618225631 ++ [451236451261]) ++ [370378118731]) 2 := by
  apply Tree.branch (good := [740756237461]) (divs := [2, 3, 5, 7, 19, 23, 37, 47, 71, 1789, 448999]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_1_0

/-- All physically possible remainders of size at most three are excluded for the selected suppliers 225618225631 and 451236451261. -/
theorem certified : Tree (enlarged 225618225631 ++ [451236451261]) 3 := by
  apply Tree.branch (good := [289075604863, 370378118731]) (divs := [2, 3, 5, 7, 17, 31, 41, 139, 251, 337, 1789, 4813, 37309, 52051, 172561, 448999]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact node_0
  · exact node_1

#print axioms certified
end Support26407BCDEBeyondFortyRow451236451261
