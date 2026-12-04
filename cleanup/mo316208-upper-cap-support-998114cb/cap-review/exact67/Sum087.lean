import ExactTileC90Quartets
import Trace021
import Trace045
import Trace049

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt087 (q : List Edge) (hq : q ∈ quartetsAt 87) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 87 = [q021, q045, q049] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact exclude021 chosen
  · exact exclude045 chosen
  · exact exclude049 chosen
end ExactTileC90All
