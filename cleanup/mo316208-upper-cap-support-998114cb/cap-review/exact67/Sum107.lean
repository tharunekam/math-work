import ExactTileC90Quartets
import Trace058
import Trace061

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt107 (q : List Edge) (hq : q ∈ quartetsAt 107) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 107 = [q058, q061] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact exclude058 chosen
  · exact exclude061 chosen
end ExactTileC90All
