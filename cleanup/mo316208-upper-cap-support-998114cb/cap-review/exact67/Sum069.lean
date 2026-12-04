import ExactTileC90Quartets
import Trace003
import Trace020
import Trace031

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt069 (q : List Edge) (hq : q ∈ quartetsAt 69) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 69 = [q003, q020, q031] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact exclude003 chosen
  · exact exclude020 chosen
  · exact exclude031 chosen
end ExactTileC90All
