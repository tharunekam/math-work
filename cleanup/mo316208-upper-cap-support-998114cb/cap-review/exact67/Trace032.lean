import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q032 : List Edge := [(30,69), (42,57), (56,43), (82,17)]

private theorem n32_3 : ExactCoverTrace.Refutation (required q032) hits (options q032) [⟨.T, 26, 4⟩, ⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 11⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q032 [⟨.T, 26, 4⟩, ⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] (⟨false, 11⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n32_2 : ExactCoverTrace.Refutation (required q032) hits (options q032) [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q032 [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] (⟨false, 2⟩ : Slot) = [⟨.T, 26, 4⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n32_3

private theorem n32_1 : ExactCoverTrace.Refutation (required q032) hits (options q032) [⟨.G, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q032 [⟨.G, 43, 7⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n32_2

private theorem n32_0 : ExactCoverTrace.Refutation (required q032) hits (options q032) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q032 [] (⟨false, 1⟩ : Slot) = [⟨.G, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n32_1

theorem exclude032 (chosen : Tile → Prop) : ¬ DegreeCover q032 chosen :=
  noCoverOfTrace n32_0 chosen
end ExactTileC90All
