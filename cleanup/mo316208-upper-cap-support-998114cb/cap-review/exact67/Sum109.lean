import ExactTileC90Quartets
import Trace038

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt109 (q : List Edge) (hq : q ∈ quartetsAt 109) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 109 = [q038] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exact exclude038 chosen
end ExactTileC90All
