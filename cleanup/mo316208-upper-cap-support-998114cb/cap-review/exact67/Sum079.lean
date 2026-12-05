import ExactTileC90Quartets
import Trace009
import Trace010
import Trace039
import Trace043

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt079 (q : List Edge) (hq : q ∈ quartetsAt 79) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 79 = [q009, q010, q039, q043] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact exclude009 chosen
  · exact exclude010 chosen
  · exact exclude039 chosen
  · exact exclude043 chosen
end ExactTileC90All
