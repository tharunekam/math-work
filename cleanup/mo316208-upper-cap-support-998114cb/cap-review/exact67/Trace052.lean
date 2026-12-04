import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q052 : List Edge := [(44,47), (48,43), (50,41), (68,23)]

private theorem n52_2 : ExactCoverTrace.Refutation (required q052) hits (options q052) [⟨.G, 41, -6⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q052 [⟨.G, 41, -6⟩, ⟨.K, 26, -2⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n52_3 : ExactCoverTrace.Refutation (required q052) hits (options q052) [⟨.T, 41, -6⟩, ⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q052 [⟨.T, 41, -6⟩, ⟨.K, 26, -2⟩] (⟨false, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n52_1 : ExactCoverTrace.Refutation (required q052) hits (options q052) [⟨.K, 26, -2⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q052 [⟨.K, 26, -2⟩] (⟨true, 5⟩ : Slot) = [⟨.T, 41, -6⟩, ⟨.G, 41, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n52_3
  · exact n52_2

private theorem n52_4 : ExactCoverTrace.Refutation (required q052) hits (options q052) [⟨.K, 38, -3⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 5⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q052 [⟨.K, 38, -3⟩] (⟨true, 5⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n52_0 : ExactCoverTrace.Refutation (required q052) hits (options q052) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q052 [] (⟨true, 2⟩ : Slot) = [⟨.K, 38, -3⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n52_4
  · exact n52_1

theorem exclude052 (chosen : Tile → Prop) : ¬ DegreeCover q052 chosen :=
  noCoverOfTrace n52_0 chosen
end ExactTileC90All
