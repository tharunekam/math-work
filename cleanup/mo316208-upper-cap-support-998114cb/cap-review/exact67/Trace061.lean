import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q061 : List Edge := [(52,55), (56,51), (58,49), (76,31)]

private theorem n61_0 : ExactCoverTrace.Refutation (required q061) hits (options q061) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q061 [] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

theorem exclude061 (chosen : Tile → Prop) : ¬ DegreeCover q061 chosen :=
  noCoverOfTrace n61_0 chosen
end ExactTileC90All
