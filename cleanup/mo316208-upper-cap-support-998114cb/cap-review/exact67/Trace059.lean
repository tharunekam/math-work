import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q059 : List Edge := [(50,53), (54,49), (56,47), (74,29)]

private theorem n59_0 : ExactCoverTrace.Refutation (required q059) hits (options q059) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q059 [] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude059 (chosen : Tile → Prop) : ¬ DegreeCover q059 chosen :=
  noCoverOfTrace n59_0 chosen
end ExactTileC90All
