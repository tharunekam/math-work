import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q009 : List Edge := [(8,71), (22,57), (32,47), (44,35)]

private theorem n9_4 : ExactCoverTrace.Refutation (required q009) hits (options q009) [⟨.K, 80, 1⟩, ⟨.T, 26, 4⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q009 [⟨.K, 80, 1⟩, ⟨.T, 26, 4⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] (⟨false, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n9_3 : ExactCoverTrace.Refutation (required q009) hits (options q009) [⟨.T, 26, 4⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 92⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q009 [⟨.T, 26, 4⟩, ⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] (⟨true, 92⟩ : Slot) = [⟨.K, 80, 1⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n9_4

private theorem n9_2 : ExactCoverTrace.Refutation (required q009) hits (options q009) [⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q009 [⟨.K, 25, 2⟩, ⟨.K, 38, -3⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 26, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n9_3

private theorem n9_1 : ExactCoverTrace.Refutation (required q009) hits (options q009) [⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q009 [⟨.K, 38, -3⟩] (⟨false, 1⟩ : Slot) = [⟨.K, 25, 2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n9_2

private theorem n9_0 : ExactCoverTrace.Refutation (required q009) hits (options q009) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q009 [] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n9_1

theorem exclude009 (chosen : Tile → Prop) : ¬ DegreeCover q009 chosen :=
  noCoverOfTrace n9_0 chosen
end ExactTileC90All
