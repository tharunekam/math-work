import ExactTileC90Quartets
import Trace024
import Trace035

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt073 (q : List Edge) (hq : q ∈ quartetsAt 73) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 73 = [q024, q035] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact exclude024 chosen
  · exact exclude035 chosen
end ExactTileC90All
