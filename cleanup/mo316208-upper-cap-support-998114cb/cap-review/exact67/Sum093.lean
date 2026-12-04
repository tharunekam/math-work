import ExactTileC90Quartets
import Trace022
import Trace041
import Trace050

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt093 (q : List Edge) (hq : q ∈ quartetsAt 93) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 93 = [q022, q041, q050] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact exclude022 chosen
  · exact exclude041 chosen
  · exact exclude050 chosen
end ExactTileC90All
