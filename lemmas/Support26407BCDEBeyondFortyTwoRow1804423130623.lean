prelude
import Support26407BCDEBeyondFortyTree
import Support26407BCDEBeyondFastBox
import Support26407BCDEBeyondSecond
import Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567
import Support26407BCDEBeyondFortyTwoBranch1804423130623_12464273528383
import Support26407BCDEBeyondFortyTwoBranch1804423130623_15185503975423
import Support26407BCDEBeyondFortyTwoBranch1804423130623_22539944026111
import Support26407BCDEBeyondFortyTwoBranch1804423130623_38912853942271

namespace Support26407BCDEBeyondFortyTwoRow1804423130623
open Support26407BCDEBeyondForty Support26407BCDEBeyondSecond

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

theorem certified : Tree (enlarged 92594535421 ++ [1804423130623]) 5 := by
  apply Tree.branch (good := [9728213485567, 12464273528383, 15185503975423, 22539944026111, 38912853942271]) (divs := [2, 3, 5, 7, 13, 17, 19, 23, 31, 47, 59, 109, 131, 151, 197, 251, 307, 431, 509, 20333, 31013, 194069, 263399, 525697]) (by decide +kernel) (by
    constructor
    · decide +kernel
    · decide +kernel
    · apply Support26407BCDEBeyondFastBox.sound
      decide +kernel)
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_9728213485567.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_12464273528383.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_15185503975423.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_22539944026111.certified
  · exact Support26407BCDEBeyondFortyTwoBranch1804423130623_38912853942271.certified

#print axioms certified
end Support26407BCDEBeyondFortyTwoRow1804423130623
