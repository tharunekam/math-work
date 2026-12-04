import ExactTileC90Quartets

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem noneAt149 (q : List Edge) (hq : q ∈ quartetsAt 149) (chosen : Tile → Prop) :
    ¬ DegreeCover q chosen := by
  rw [show quartetsAt 149 = [] by decide] at hq
  simp at hq
end ExactTileC90All
