import ExactTileC90Quartets
import Trace014
import Trace028
import Trace048
import Trace054

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt101 (q : List Edge) (hq : q ∈ quartetsAt 101) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 101 = [q014, q028, q048, q054] by decide] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact exclude014 chosen
  · exact exclude028 chosen
  · exact exclude048 chosen
  · exact exclude054 chosen
end ExactTileC90All
