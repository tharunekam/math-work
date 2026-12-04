import ExactTileC90Quartets
import Trace037
import Trace059

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt103 (q : List Edge) (hq : q ∈ quartetsAt 103) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 103 = [q037, q059] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact exclude037 chosen
  · exact exclude059 chosen
end ExactTileC90All
