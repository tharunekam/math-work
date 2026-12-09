prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondSecond

namespace Support26407BCDEBeyondFortyRow1804423130623
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

private theorem node_0_0 : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [94816798395391]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0_1 : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) ++ [115517268353023]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_0 : Tree ((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) 2 := by
  apply Tree.branch (good := [94816798395391, 115517268353023]) (divs := [2, 3, 5, 7, 19, 29, 31, 53, 61, 73, 1069, 1153, 2351, 9293, 65687, 700573]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact node_0_0
  · exact node_0_1

private theorem node_1_0 : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [12464273528383]) ++ [38912853942271]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_1 : Tree ((enlarged 92594535421 ++ [1804423130623]) ++ [12464273528383]) 2 := by
  apply Tree.branch (good := [38912853942271]) (divs := [3, 5, 7, 11, 17, 29, 31, 41, 109, 251, 307, 31013, 194069]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_1_0

private theorem node_2_0 : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [15185503975423]) ++ [22539944026111]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2_1 : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [15185503975423]) ++ [38912853942271]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_2 : Tree ((enlarged 92594535421 ++ [1804423130623]) ++ [15185503975423]) 2 := by
  apply Tree.branch (good := [22539944026111, 38912853942271]) (divs := [2, 3, 5, 7, 13, 109, 151, 197, 251, 307, 31013, 194069, 263399]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact node_2_0
  · exact node_2_1

private theorem node_3_0 : Tree (((enlarged 92594535421 ++ [1804423130623]) ++ [22539944026111]) ++ [15185503975423]) 1 := by
  apply Tree.branch (good := []) (divs := []) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  exact False.elim (List.not_mem_nil hm)

private theorem node_3 : Tree ((enlarged 92594535421 ++ [1804423130623]) ++ [22539944026111]) 2 := by
  apply Tree.branch (good := [15185503975423]) (divs := [2, 3, 5, 7, 13, 17, 19, 31, 47, 59, 151, 197, 509, 263399, 525697]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact node_3_0

/-- All physically possible remainders of size at most three are excluded for the selected suppliers 92594535421 and 1804423130623. -/
theorem certified : Tree (enlarged 92594535421 ++ [1804423130623]) 3 := by
  apply Tree.branch (good := [9728213485567, 12464273528383, 15185503975423, 22539944026111]) (divs := [2, 3, 5, 7, 13, 17, 19, 23, 31, 47, 59, 131, 151, 197, 431, 509, 20333, 263399, 525697]) (by decide +kernel) (by constructor <;> decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact node_0
  · exact node_1
  · exact node_2
  · exact node_3

#print axioms certified
end Support26407BCDEBeyondFortyRow1804423130623
