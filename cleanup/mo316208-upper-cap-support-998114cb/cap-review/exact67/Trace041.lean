import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q041 : List Edge := [(36,57), (42,51), (50,43), (78,15)]

private theorem n41_3 : ExactCoverTrace.Refutation (required q041) hits (options q041) [⟨.T, 38, 6⟩, ⟨.K, 25, -2⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q041 [⟨.T, 38, 6⟩, ⟨.K, 25, -2⟩, ⟨.K, 25, 2⟩] (⟨true, 0⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n41_2 : ExactCoverTrace.Refutation (required q041) hits (options q041) [⟨.K, 25, -2⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q041 [⟨.K, 25, -2⟩, ⟨.K, 25, 2⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 38, 6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n41_3

private theorem n41_6 : ExactCoverTrace.Refutation (required q041) hits (options q041) [⟨.G, 20, 3⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q041 [⟨.G, 20, 3⟩, ⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩] (⟨true, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n41_5 : ExactCoverTrace.Refutation (required q041) hits (options q041) [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q041 [⟨.T, 30, -5⟩, ⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩] (⟨false, 2⟩ : Slot) = [⟨.G, 20, 3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n41_6

private theorem n41_4 : ExactCoverTrace.Refutation (required q041) hits (options q041) [⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q041 [⟨.K, 37, -3⟩, ⟨.K, 25, 2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n41_5

private theorem n41_1 : ExactCoverTrace.Refutation (required q041) hits (options q041) [⟨.K, 25, 2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q041 [⟨.K, 25, 2⟩] (⟨true, 1⟩ : Slot) = [⟨.K, 37, -3⟩, ⟨.K, 25, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n41_4
  · exact n41_2

private theorem n41_0 : ExactCoverTrace.Refutation (required q041) hits (options q041) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q041 [] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n41_1

theorem exclude041 (chosen : Tile → Prop) : ¬ DegreeCover q041 chosen :=
  noCoverOfTrace n41_0 chosen
end ExactTileC90All
