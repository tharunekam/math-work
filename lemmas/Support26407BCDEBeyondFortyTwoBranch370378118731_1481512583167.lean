prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167_1481512583167
import Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167_1804423130623
import Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167_4541118036991

namespace Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 137437872127 ++ [370378118731]) ++ [1481512583167]) 4 := by
  apply Tree.branch (good := [1481512583167, 1804423130623, 4541118036991]) (divs := [2, 3, 5, 7, 11, 19, 23, 31, 47, 59, 89, 113, 191, 937, 13367, 70393, 72997]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167_1481512583167.certified
  · exact Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167_1804423130623.certified
  · exact Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167_4541118036991.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch370378118731_1481512583167
