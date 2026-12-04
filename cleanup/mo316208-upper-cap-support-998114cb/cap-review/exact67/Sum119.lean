import ExactTileC90Quartets
import Trace029
import Trace030
import Trace064

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt119 (q : List Edge) (hq : q ∈ quartetsAt 119) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 119 = [q029, q030, q064] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact exclude029 chosen
  · exact exclude030 chosen
  · exact exclude064 chosen
end ExactTileC90All
