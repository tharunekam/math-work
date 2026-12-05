import ExactTileC90Quartets
import Trace032
import Trace056

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt099 (q : List Edge) (hq : q ∈ quartetsAt 99) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 99 = [q032, q056] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact exclude032 chosen
  · exact exclude056 chosen
end ExactTileC90All
