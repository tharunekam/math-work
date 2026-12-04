import ExactTileC90Quartets

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt049 (q : List Edge) (hq : q ∈ quartetsAt 49) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 49 = [] by decide] at hq
  simp at hq
end ExactTileC90All
