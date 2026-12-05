import ExactTileC90Quartets
import Trace000

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt063 (q : List Edge) (hq : q ∈ quartetsAt 63) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 63 = [q000] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exact exclude000 chosen
end ExactTileC90All
