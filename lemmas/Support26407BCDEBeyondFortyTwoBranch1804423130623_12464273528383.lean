prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch1804423130623_12464273528383_38912853942271
import Support26407BCDEBeyondFortyTwoBranch1804423130623_12464273528383_94816798395391
import Support26407BCDEBeyondFortyTwoBranch1804423130623_12464273528383_115517268353023

namespace Support26407BCDEBeyondFortyTwoBranch1804423130623_12464273528383
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 92594535421 ++ [1804423130623]) ++ [12464273528383]) 4 := by
  apply Tree.branch (good := [38912853942271, 94816798395391, 115517268353023]) (divs := [2, 3, 5, 7, 11, 17, 29, 31, 37, 41, 53, 61, 73, 89, 109, 251, 307, 1069, 1153, 31013, 65687, 86297, 194069]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_12464273528383_38912853942271.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_12464273528383_94816798395391.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_12464273528383_115517268353023.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch1804423130623_12464273528383
