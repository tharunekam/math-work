import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q024 : List Edge := [(26,47), (32,41), (40,33), (68,5)]

private theorem n24_0 : ExactCoverTrace.Refutation (required q024) hits (options q024) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q024 [] (⟨true, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude024 (chosen : Tile → Prop) : ¬ DegreeCover q024 chosen :=
  noCoverOfTrace n24_0 chosen
end ExactTileC90All
