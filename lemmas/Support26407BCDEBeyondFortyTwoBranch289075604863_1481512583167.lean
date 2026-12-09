prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167_22539944026111
import Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167_36990674177791
import Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167_38912853942271
import Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167_47408399197531

namespace Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 137437872127 ++ [289075604863]) ++ [1481512583167]) 4 := by
  apply Tree.branch (good := [22539944026111, 36990674177791, 38912853942271, 47408399197531]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 197, 251, 307, 1087, 194069, 263399]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167_22539944026111.certified
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167_36990674177791.certified
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167_38912853942271.certified
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167_47408399197531.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch289075604863_1481512583167
