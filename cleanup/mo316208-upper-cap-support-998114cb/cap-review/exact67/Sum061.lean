import ExactTileC90Quartets
import Trace008

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt061 (q : List Edge) (hq : q ∈ quartetsAt 61) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 61 = [q008] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exact exclude008 chosen
end ExactTileC90All
