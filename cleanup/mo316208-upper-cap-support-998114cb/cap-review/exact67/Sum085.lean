import ExactTileC90Quartets
import Trace036
import Trace044

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt085 (q : List Edge) (hq : q ∈ quartetsAt 85) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 85 = [q036, q044] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact exclude036 chosen
  · exact exclude044 chosen
end ExactTileC90All
