import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q054 : List Edge := [(46,55), (58,43), (68,33), (82,19)]

private theorem n54_0 : ExactCoverTrace.Refutation (required q054) hits (options q054) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q054 [] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude054 (chosen : Tile → Prop) : ¬ DegreeCover q054 chosen :=
  noCoverOfTrace n54_0 chosen
end ExactTileC90All
