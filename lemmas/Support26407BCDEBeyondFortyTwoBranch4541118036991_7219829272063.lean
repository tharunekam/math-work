prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch4541118036991_7219829272063_7540667007253
import Support26407BCDEBeyondFortyTwoBranch4541118036991_7219829272063_9728213485567
import Support26407BCDEBeyondFortyTwoBranch4541118036991_7219829272063_12464273528383

namespace Support26407BCDEBeyondFortyTwoBranch4541118036991_7219829272063
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 92594535421 ++ [4541118036991]) ++ [7219829272063]) 4 := by
  apply Tree.branch (good := [7540667007253, 9728213485567, 12464273528383]) (divs := [2, 3, 5, 7, 11, 17, 19, 23, 29, 37, 47, 83, 89, 103, 113, 131, 431, 3929, 20333]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch4541118036991_7219829272063_7540667007253.certified
  · exact Support26407BCDEBeyondFortyTwoBranch4541118036991_7219829272063_9728213485567.certified
  · exact Support26407BCDEBeyondFortyTwoBranch4541118036991_7219829272063_12464273528383.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch4541118036991_7219829272063
