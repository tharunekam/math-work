import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q028 : List Edge := [(28,73), (46,55), (48,53), (52,49)]

private theorem n28_0 : ExactCoverTrace.Refutation (required q028) hits (options q028) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q028 [] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude028 (chosen : Tile → Prop) : ¬ DegreeCover q028 chosen :=
  noCoverOfTrace n28_0 chosen
end ExactTileC90All
