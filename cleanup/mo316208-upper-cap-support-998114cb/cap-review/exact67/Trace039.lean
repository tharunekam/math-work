import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q039 : List Edge := [(34,45), (50,29), (56,23), (78,1)]

private theorem n39_2 : ExactCoverTrace.Refutation (required q039) hits (options q039) [⟨.T, 29, -4⟩, ⟨.G, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q039 [⟨.T, 29, -4⟩, ⟨.G, 42, -7⟩] (⟨true, 8⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n39_1 : ExactCoverTrace.Refutation (required q039) hits (options q039) [⟨.G, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q039 [⟨.G, 42, -7⟩] (⟨true, 5⟩ : Slot) = [⟨.T, 29, -4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n39_2

private theorem n39_0 : ExactCoverTrace.Refutation (required q039) hits (options q039) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q039 [] (⟨true, 0⟩ : Slot) = [⟨.G, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n39_1

theorem exclude039 (chosen : Tile → Prop) : ¬ DegreeCover q039 chosen :=
  noCoverOfTrace n39_0 chosen
end ExactTileC90All
