import ExactTileC90Quartets
import Trace007
import Trace017

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt089 (q : List Edge) (hq : q ∈ quartetsAt 89) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 89 = [q007, q017] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact exclude007 chosen
  · exact exclude017 chosen
end ExactTileC90All
