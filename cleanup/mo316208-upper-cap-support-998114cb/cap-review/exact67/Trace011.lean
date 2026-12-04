import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q011 : List Edge := [(8,73), (34,47), (48,33), (60,21)]

private theorem n11_0 : ExactCoverTrace.Refutation (required q011) hits (options q011) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q011 [] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude011 (chosen : Tile → Prop) : ¬ DegreeCover q011 chosen :=
  noCoverOfTrace n11_0 chosen
end ExactTileC90All
