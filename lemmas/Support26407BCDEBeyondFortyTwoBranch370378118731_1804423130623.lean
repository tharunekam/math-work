prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch370378118731_1804423130623_1481512583167

namespace Support26407BCDEBeyondFortyTwoBranch370378118731_1804423130623
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 137437872127 ++ [370378118731]) ++ [1804423130623]) 4 := by
  apply Tree.branch (good := [1481512583167]) (divs := [2, 3, 5, 7, 13, 19, 23, 47, 59, 113, 191, 7333, 13367, 70393, 72997]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact Support26407BCDEBeyondFortyTwoBranch370378118731_1804423130623_1481512583167.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch370378118731_1804423130623
