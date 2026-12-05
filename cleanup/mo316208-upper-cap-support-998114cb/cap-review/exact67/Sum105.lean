import ExactTileC90Quartets
import Trace033
import Trace051
import Trace057

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt105 (q : List Edge) (hq : q ∈ quartetsAt 105) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 105 = [q033, q051, q057] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact exclude033 chosen
  · exact exclude051 chosen
  · exact exclude057 chosen
end ExactTileC90All
