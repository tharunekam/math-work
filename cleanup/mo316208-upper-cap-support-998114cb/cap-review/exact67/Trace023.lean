import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q023 : List Edge := [(26,29), (30,25), (32,23), (50,5)]

private theorem n23_0 : ExactCoverTrace.Refutation (required q023) hits (options q023) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 14⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q023 [] (⟨false, 14⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude023 (chosen : Tile → Prop) : ¬ DegreeCover q023 chosen :=
  noCoverOfTrace n23_0 chosen
end ExactTileC90All
