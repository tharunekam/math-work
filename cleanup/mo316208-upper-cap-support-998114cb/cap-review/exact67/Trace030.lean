import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q030 : List Edge := [(28,91), (56,63), (64,55), (70,49)]

private theorem n30_0 : ExactCoverTrace.Refutation (required q030) hits (options q030) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q030 [] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude030 (chosen : Tile → Prop) : ¬ DegreeCover q030 chosen :=
  noCoverOfTrace n30_0 chosen
end ExactTileC90All
