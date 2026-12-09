prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch1481512583167_289075604863
import Support26407BCDEBeyondFortyTwoBranch1481512583167_370378118731
import Support26407BCDEBeyondFortyTwoBranch1481512583167_451236451261

namespace Support26407BCDEBeyondFortyTwoRow1481512583167
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree (enlarged 225618225631 ++ [1481512583167]) 5 := by
  apply Tree.branch (good := [289075604863, 370378118731, 451236451261]) (divs := [2, 3, 5, 7, 17, 23, 31, 37, 41, 139, 251, 337, 1789, 4813, 37309, 52051, 172561, 448999]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch1481512583167_289075604863.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1481512583167_370378118731.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1481512583167_451236451261.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoRow1481512583167
