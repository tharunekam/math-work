import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q053 : List Edge := [(46,49), (50,45), (52,43), (70,25)]

private theorem n53_0 : ExactCoverTrace.Refutation (required q053) hits (options q053) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q053 [] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude053 (chosen : Tile → Prop) : ¬ DegreeCover q053 chosen :=
  noCoverOfTrace n53_0 chosen
end ExactTileC90All
