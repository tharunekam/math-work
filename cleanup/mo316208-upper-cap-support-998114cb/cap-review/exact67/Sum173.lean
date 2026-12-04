import ExactTileC90Quartets

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt173 (q : List Edge) (hq : q ∈ quartetsAt 173) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 173 = [] by decide] at hq
  simp at hq
end ExactTileC90All
