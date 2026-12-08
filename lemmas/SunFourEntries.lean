import SunFourPair00
import SunFourPair01
import SunFourPair04
import SunFourPair09
import SunFourPair11
import SunFourPair14
import SunFourPair19
import SunFourPair44
import SunFourPair49
import SunFourPair99

namespace SunFiniteFourMillion
open SunBitset SunFiniteCoverage SunResidueMask
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4194306

def entries : List Entry := [entry_0_0, entry_0_1, entry_0_4, entry_0_9, entry_1_1, entry_1_4, entry_1_9, entry_4_4, entry_4_9, entry_9_9]

theorem checked (e : Entry) (he : e ∈ entries) : entryCorrect 262144 squares e := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_0_0
  · exact check_0_1
  · exact check_0_4
  · exact check_0_9
  · exact check_1_1
  · exact check_1_4
  · exact check_1_9
  · exact check_4_4
  · exact check_4_9
  · exact check_9_9

end SunFiniteFourMillion
