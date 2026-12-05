import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q001 : List Edge := [(0,77), (22,55), (28,49), (44,33)]

private theorem n1_0 : ExactCoverTrace.Refutation (required q001) hits (options q001) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q001 [] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude001 (chosen : Tile → Prop) : ¬ DegreeCover q001 chosen :=
  noCoverOfTrace n1_0 chosen
end ExactTileC90All
