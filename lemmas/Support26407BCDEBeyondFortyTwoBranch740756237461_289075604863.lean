prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch740756237461_289075604863_451236451261
import Support26407BCDEBeyondFortyTwoBranch740756237461_289075604863_1481512583167

namespace Support26407BCDEBeyondFortyTwoBranch740756237461_289075604863
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 225618225631 ++ [740756237461]) ++ [289075604863]) 4 := by
  apply Tree.branch (good := [451236451261, 1481512583167]) (divs := [2, 3, 5, 7, 13, 19, 23, 37, 47, 191, 197, 251, 1789, 4813, 7333, 448999]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch740756237461_289075604863_451236451261.certified
  · exact Support26407BCDEBeyondFortyTwoBranch740756237461_289075604863_1481512583167.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch740756237461_289075604863
