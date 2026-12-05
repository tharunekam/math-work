import ExactTileC90Quartets
import Trace016
import Trace027

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt065 (q : List Edge) (hq : q ∈ quartetsAt 65) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 65 = [q016, q027] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact exclude016 chosen
  · exact exclude027 chosen
end ExactTileC90All
