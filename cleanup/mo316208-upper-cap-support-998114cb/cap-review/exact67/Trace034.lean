import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q034 : List Edge := [(32,35), (36,31), (38,29), (56,11)]

private theorem n34_3 : ExactCoverTrace.Refutation (required q034) hits (options q034) [⟨.G, 32, -5⟩, ⟨.T, 43, 7⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q034 [⟨.G, 32, -5⟩, ⟨.T, 43, 7⟩, ⟨.T, 30, -5⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n34_2 : ExactCoverTrace.Refutation (required q034) hits (options q034) [⟨.T, 43, 7⟩, ⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q034 [⟨.T, 43, 7⟩, ⟨.T, 30, -5⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n34_3

private theorem n34_1 : ExactCoverTrace.Refutation (required q034) hits (options q034) [⟨.T, 30, -5⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q034 [⟨.T, 30, -5⟩] (⟨false, 1⟩ : Slot) = [⟨.T, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n34_2

private theorem n34_0 : ExactCoverTrace.Refutation (required q034) hits (options q034) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 0⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q034 [] (⟨true, 0⟩ : Slot) = [⟨.T, 30, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n34_1

theorem exclude034 (chosen : Tile → Prop) : ¬ DegreeCover q034 chosen :=
  noCoverOfTrace n34_0 chosen
end ExactTileC90All
