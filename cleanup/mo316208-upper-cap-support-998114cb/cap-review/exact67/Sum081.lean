import ExactTileC90Quartets
import Trace011
import Trace013

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt081 (q : List Edge) (hq : q ∈ quartetsAt 81) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 81 = [q011, q013] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact exclude011 chosen
  · exact exclude013 chosen
end ExactTileC90All
