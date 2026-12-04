import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q015 : List Edge := [(22,25), (26,21), (28,19), (46,1)]

private theorem n15_3 : ExactCoverTrace.Refutation (required q015) hits (options q015) [⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩, ⟨.G, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 17⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q015 [⟨.T, 24, -3⟩, ⟨.K, 26, -2⟩, ⟨.G, 37, -6⟩] (⟨true, 17⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n15_2 : ExactCoverTrace.Refutation (required q015) hits (options q015) [⟨.K, 26, -2⟩, ⟨.G, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q015 [⟨.K, 26, -2⟩, ⟨.G, 37, -6⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 24, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n15_3

private theorem n15_5 : ExactCoverTrace.Refutation (required q015) hits (options q015) [⟨.T, 24, -3⟩, ⟨.T, 32, -5⟩, ⟨.G, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 3⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q015 [⟨.T, 24, -3⟩, ⟨.T, 32, -5⟩, ⟨.G, 37, -6⟩] (⟨false, 3⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n15_4 : ExactCoverTrace.Refutation (required q015) hits (options q015) [⟨.T, 32, -5⟩, ⟨.G, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q015 [⟨.T, 32, -5⟩, ⟨.G, 37, -6⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 24, -3⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n15_5

private theorem n15_1 : ExactCoverTrace.Refutation (required q015) hits (options q015) [⟨.G, 37, -6⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q015 [⟨.G, 37, -6⟩] (⟨true, 2⟩ : Slot) = [⟨.T, 32, -5⟩, ⟨.K, 26, -2⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact n15_4
  · exact n15_2

private theorem n15_0 : ExactCoverTrace.Refutation (required q015) hits (options q015) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q015 [] (⟨true, 1⟩ : Slot) = [⟨.G, 37, -6⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n15_1

theorem exclude015 (chosen : Tile → Prop) : ¬ DegreeCover q015 chosen :=
  noCoverOfTrace n15_0 chosen
end ExactTileC90All
