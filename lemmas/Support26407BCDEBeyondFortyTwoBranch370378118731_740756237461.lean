prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_7219829272063
import Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_7540667007253
import Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_9728213485567
import Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_12464273528383
import Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_15185503975423
import Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_22539944026111

namespace Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree ((enlarged 137437872127 ++ [370378118731]) ++ [740756237461]) 4 := by
  apply Tree.branch (good := [7219829272063, 7540667007253, 9728213485567, 12464273528383, 15185503975423, 22539944026111]) (divs := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 47, 59, 113, 197, 431, 3929, 263399]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_7219829272063.certified
  · exact Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_7540667007253.certified
  · exact Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_9728213485567.certified
  · exact Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_12464273528383.certified
  · exact Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_15185503975423.certified
  · exact Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461_22539944026111.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoBranch370378118731_740756237461
