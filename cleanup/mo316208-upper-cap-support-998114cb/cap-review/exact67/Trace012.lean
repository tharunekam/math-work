import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q012 : List Edge := [(18,57), (30,45), (44,31), (70,5)]

private theorem n12_3 : ExactCoverTrace.Refutation (required q012) hits (options q012) [⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q012 [⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] (⟨true, 0⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n12_2 : ExactCoverTrace.Refutation (required q012) hits (options q012) [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q012 [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 36, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n12_3

private theorem n12_1 : ExactCoverTrace.Refutation (required q012) hits (options q012) [⟨.G, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q012 [⟨.G, 43, 7⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n12_2

private theorem n12_0 : ExactCoverTrace.Refutation (required q012) hits (options q012) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q012 [] (⟨false, 1⟩ : Slot) = [⟨.G, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n12_1

theorem exclude012 (chosen : Tile → Prop) : ¬ DegreeCover q012 chosen :=
  noCoverOfTrace n12_0 chosen
end ExactTileC90All
