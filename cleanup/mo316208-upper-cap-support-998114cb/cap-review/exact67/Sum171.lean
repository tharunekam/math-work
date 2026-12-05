import ExactTileC90Quartets

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt171 (q : List Edge) (hq : q ∈ quartetsAt 171) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 171 = [] by decide] at hq
  simp at hq
end ExactTileC90All
