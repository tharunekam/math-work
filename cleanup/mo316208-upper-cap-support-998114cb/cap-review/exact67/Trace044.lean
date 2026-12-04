import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q044 : List Edge := [(38,47), (50,35), (60,25), (74,11)]

private theorem n44_3 : ExactCoverTrace.Refutation (required q044) hits (options q044) [⟨.G, 38, -5⟩, ⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q044 [⟨.G, 38, -5⟩, ⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n44_2 : ExactCoverTrace.Refutation (required q044) hits (options q044) [⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q044 [⟨.H, 42, -2⟩, ⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.G, 38, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n44_3

private theorem n44_5 : ExactCoverTrace.Refutation (required q044) hits (options q044) [⟨.G, 38, -5⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q044 [⟨.G, 38, -5⟩, ⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨true, 1⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n44_4 : ExactCoverTrace.Refutation (required q044) hits (options q044) [⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 8⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q044 [⟨.T, 42, -7⟩, ⟨.K, 26, -2⟩] (⟨true, 8⟩ : Slot) = [⟨.G, 38, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n44_5

private theorem n44_1 : ExactCoverTrace.Refutation (required q044) hits (options q044) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q044 [⟨.K, 26, -2⟩] (⟨true, 0⟩ : Slot) = [⟨.T, 42, -7⟩, ⟨.H, 42, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n44_4
  · exact n44_2

private theorem n44_6 : ExactCoverTrace.Refutation (required q044) hits (options q044) [⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q044 [⟨.K, 38, -3⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n44_0 : ExactCoverTrace.Refutation (required q044) hits (options q044) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q044 [] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n44_6
  · exact n44_1

theorem exclude044 (chosen : Tile → Prop) : ¬ DegreeCover q044 chosen :=
  noCoverOfTrace n44_0 chosen
end ExactTileC90All
