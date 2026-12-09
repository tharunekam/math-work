prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch451236451261_289075604863_1481512583167
import Support26407BCDEBeyondFortyTwoBranch451236451261_289075604863_1804423130623

namespace Support26407BCDEBeyondFortyTwoBranch451236451261_289075604863
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 225618225631 ++ [451236451261]) ++ [289075604863]) 4 := by
  apply Tree.branch (good := [1481512583167, 1804423130623]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 23, 47, 59, 71, 191, 7333, 13367, 70393]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch451236451261_289075604863_1481512583167.certified
  · exact Support26407BCDEBeyondFortyTwoBranch451236451261_289075604863_1804423130623.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch451236451261_289075604863
