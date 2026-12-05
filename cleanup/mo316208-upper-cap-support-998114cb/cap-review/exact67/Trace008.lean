import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q008 : List Edge := [(8,53), (26,35), (28,33), (32,29)]

private theorem n8_0 : ExactCoverTrace.Refutation (required q008) hits (options q008) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q008 [] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude008 (chosen : Tile → Prop) : ¬ DegreeCover q008 chosen :=
  noCoverOfTrace n8_0 chosen
end ExactTileC90All
