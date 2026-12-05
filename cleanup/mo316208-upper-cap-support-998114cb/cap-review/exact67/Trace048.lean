import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q048 : List Edge := [(40,61), (46,55), (54,47), (82,19)]

private theorem n48_0 : ExactCoverTrace.Refutation (required q048) hits (options q048) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q048 [] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude048 (chosen : Tile → Prop) : ¬ DegreeCover q048 chosen :=
  noCoverOfTrace n48_0 chosen
end ExactTileC90All
