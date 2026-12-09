prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_94816798395391
import Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_115517268353023
import Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_231034880786431
import Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_290631554367487

namespace Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 92594535421 ++ [1804423130623]) ++ [9728213485567]) 4 := by
  apply Tree.branch (good := [94816798395391, 115517268353023, 231034880786431, 290631554367487]) (divs := [2, 3, 5, 7, 11, 13, 19, 29, 31, 53, 61, 73, 83, 631, 1069, 1153, 1279, 2143, 2351, 3083, 9293, 17827, 28181, 33487, 41213, 65687, 700573, 1132177, 2188831]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_94816798395391.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_115517268353023.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_231034880786431.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567_290631554367487.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567
