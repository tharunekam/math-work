import ExactTileC90Quartets
import Trace062

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt111 (q : List Edge) (hq : q ∈ quartetsAt 111) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 111 = [q062] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl
  exact exclude062 chosen
end ExactTileC90All
