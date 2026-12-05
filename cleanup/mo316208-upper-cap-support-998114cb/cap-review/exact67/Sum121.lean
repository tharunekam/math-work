import ExactTileC90Quartets
import Trace018
import Trace046
import Trace060
import Trace063

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt121 (q : List Edge) (hq : q ∈ quartetsAt 121) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 121 = [q018, q046, q060, q063] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact exclude018 chosen
  · exact exclude046 chosen
  · exact exclude060 chosen
  · exact exclude063 chosen
end ExactTileC90All
