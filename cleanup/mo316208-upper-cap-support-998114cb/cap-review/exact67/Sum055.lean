import ExactTileC90Quartets
import Trace023

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt055 (q : List Edge) (hq : q ∈ quartetsAt 55) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 55 = [q023] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exact exclude023 chosen
end ExactTileC90All
