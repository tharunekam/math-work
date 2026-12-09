prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch289075604863_4541118036991_7219829272063
import Support26407BCDEBeyondFortyTwoBranch289075604863_4541118036991_7540667007253

namespace Support26407BCDEBeyondFortyTwoBranch289075604863_4541118036991
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 137437872127 ++ [289075604863]) ++ [4541118036991]) 4 := by
  apply Tree.branch (good := [7219829272063, 7540667007253]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 59, 83, 89, 103, 113, 3929, 13367, 70393]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_4541118036991_7219829272063.certified
  · exact Support26407BCDEBeyondFortyTwoBranch289075604863_4541118036991_7540667007253.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch289075604863_4541118036991
