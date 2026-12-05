import ExactTileC90Quartets
import Trace005
import Trace012
import Trace040

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt075 (q : List Edge) (hq : q ∈ quartetsAt 75) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 75 = [q005, q012, q040] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact exclude005 chosen
  · exact exclude012 chosen
  · exact exclude040 chosen
end ExactTileC90All
