prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch451236451261_370378118731_740756237461
import Support26407BCDEBeyondFortyTwoBranch451236451261_370378118731_1481512583167
import Support26407BCDEBeyondFortyTwoBranch451236451261_370378118731_1804423130623

namespace Support26407BCDEBeyondFortyTwoBranch451236451261_370378118731
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 225618225631 ++ [451236451261]) ++ [370378118731]) 4 := by
  apply Tree.branch (good := [740756237461, 1481512583167, 1804423130623]) (divs := [2, 3, 5, 7, 13, 19, 23, 37, 47, 71, 191, 1789, 7333, 448999]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch451236451261_370378118731_740756237461.certified
  · exact Support26407BCDEBeyondFortyTwoBranch451236451261_370378118731_1481512583167.certified
  · exact Support26407BCDEBeyondFortyTwoBranch451236451261_370378118731_1804423130623.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch451236451261_370378118731
