import ExactTileC90Quartets
import Trace004

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt057 (q : List Edge) (hq : q ∈ quartetsAt 57) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 57 = [q004] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exact exclude004 chosen
end ExactTileC90All
