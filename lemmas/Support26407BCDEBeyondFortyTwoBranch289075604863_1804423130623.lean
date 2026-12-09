prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_7219829272063
import Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_7540667007253
import Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_9728213485567
import Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_12464273528383
import Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_15185503975423

namespace Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 137437872127 ++ [289075604863]) ++ [1804423130623]) 4 := by
  apply Tree.branch (good := [7219829272063, 7540667007253, 9728213485567, 12464273528383, 15185503975423]) (divs := [2, 3, 5, 7, 13, 17, 19, 23, 29, 47, 59, 83, 103, 113, 431, 3929]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_7219829272063.certified
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_7540667007253.certified
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_9728213485567.certified
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_12464273528383.certified
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623_15185503975423.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch289075604863_1804423130623
