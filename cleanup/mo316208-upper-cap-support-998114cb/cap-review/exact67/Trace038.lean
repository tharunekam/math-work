import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q038 : List Edge := [(32,77), (50,59), (52,57), (56,53)]

private theorem n38_0 : ExactCoverTrace.Refutation (required q038) hits (options q038) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q038 [] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude038 (chosen : Tile → Prop) : ¬ DegreeCover q038 chosen :=
  noCoverOfTrace n38_0 chosen
end ExactTileC90All
