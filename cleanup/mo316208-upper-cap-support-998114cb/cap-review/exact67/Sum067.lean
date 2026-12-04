import ExactTileC90Quartets
import Trace002
import Trace034

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt067 (q : List Edge) (hq : q ∈ quartetsAt 67) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 67 = [q002, q034] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact exclude002 chosen
  · exact exclude034 chosen
end ExactTileC90All
