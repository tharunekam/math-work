import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q063 : List Edge := [(56,65), (68,53), (78,43), (92,29)]

private theorem n63_0 : ExactCoverTrace.Refutation (required q063) hits (options q063) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q063 [] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude063 (chosen : Tile → Prop) : ¬ DegreeCover q063 chosen :=
  noCoverOfTrace n63_0 chosen
end ExactTileC90All
