import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q057 : List Edge := [(48,57), (60,45), (70,35), (84,21)]

private theorem n57_5 : ExactCoverTrace.Refutation (required q057) hits (options q057) [⟨.K, 25, 2⟩, ⟨.K, 30, -2⟩, ⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [⟨.K, 25, 2⟩, ⟨.K, 30, -2⟩, ⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n57_4 : ExactCoverTrace.Refutation (required q057) hits (options q057) [⟨.K, 30, -2⟩, ⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [⟨.K, 30, -2⟩, ⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n57_5

private theorem n57_7 : ExactCoverTrace.Refutation (required q057) hits (options q057) [⟨.G, 32, 5⟩, ⟨.T, 24, -3⟩, ⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [⟨.G, 32, 5⟩, ⟨.T, 24, -3⟩, ⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] (⟨false, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n57_6 : ExactCoverTrace.Refutation (required q057) hits (options q057) [⟨.T, 24, -3⟩, ⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [⟨.T, 24, -3⟩, ⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] (⟨false, 2⟩ : Slot) = [⟨.G, 32, 5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n57_7

private theorem n57_3 : ExactCoverTrace.Refutation (required q057) hits (options q057) [⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [⟨.K, 32, -2⟩, ⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 24, -3⟩, ⟨.K, 30, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n57_6
  · exact n57_4

private theorem n57_2 : ExactCoverTrace.Refutation (required q057) hits (options q057) [⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [⟨.K, 41, -3⟩, ⟨.T, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n57_3

private theorem n57_10 : ExactCoverTrace.Refutation (required q057) hits (options q057) [⟨.K, 25, 2⟩, ⟨.K, 32, -2⟩, ⟨.T, 41, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [⟨.K, 25, 2⟩, ⟨.K, 32, -2⟩, ⟨.T, 41, -6⟩, ⟨.T, 42, -7⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n57_9 : ExactCoverTrace.Refutation (required q057) hits (options q057) [⟨.K, 32, -2⟩, ⟨.T, 41, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [⟨.K, 32, -2⟩, ⟨.T, 41, -6⟩, ⟨.T, 42, -7⟩] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n57_10

private theorem n57_8 : ExactCoverTrace.Refutation (required q057) hits (options q057) [⟨.T, 41, -6⟩, ⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [⟨.T, 41, -6⟩, ⟨.T, 42, -7⟩] (⟨true, 8⟩ : Slot) = [⟨.K, 32, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n57_9

private theorem n57_1 : ExactCoverTrace.Refutation (required q057) hits (options q057) [⟨.T, 42, -7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [⟨.T, 42, -7⟩] (⟨true, 5⟩ : Slot) = [⟨.T, 41, -6⟩, ⟨.K, 41, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n57_8
  · exact n57_2

private theorem n57_0 : ExactCoverTrace.Refutation (required q057) hits (options q057) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q057 [] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n57_1

theorem exclude057 (chosen : Tile → Prop) : ¬ DegreeCover q057 chosen :=
  noCoverOfTrace n57_0 chosen
end ExactTileC90All
