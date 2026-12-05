import ExactTileC90Quartets
import Trace001
import Trace006

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt077 (q : List Edge) (hq : q ∈ quartetsAt 77) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 77 = [q001, q006] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact exclude001 chosen
  · exact exclude006 chosen
end ExactTileC90All
