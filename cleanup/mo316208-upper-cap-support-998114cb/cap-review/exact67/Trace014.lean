import ExactTileC90Geometry

namespace ExactTileC90All
set_option maxHeartbeats 0
set_option maxRecDepth 100000


def q014 : List Edge := [(18,83), (44,57), (58,43), (70,31)]

private theorem n14_3 : ExactCoverTrace.Refutation (required q014) hits (options q014) [⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q014 [⟨.T, 36, -5⟩, ⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] (⟨false, 2⟩ : Slot) = [] by decide] at hr
  simp at hr

private theorem n14_2 : ExactCoverTrace.Refutation (required q014) hits (options q014) [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 6⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q014 [⟨.G, 32, -5⟩, ⟨.G, 43, 7⟩] (⟨true, 6⟩ : Slot) = [⟨.T, 36, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n14_3

private theorem n14_1 : ExactCoverTrace.Refutation (required q014) hits (options q014) [⟨.G, 43, 7⟩] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨true, 2⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q014 [⟨.G, 43, 7⟩] (⟨true, 2⟩ : Slot) = [⟨.G, 32, -5⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n14_2

private theorem n14_0 : ExactCoverTrace.Refutation (required q014) hits (options q014) [] := by
  apply ExactCoverTrace.Refutation.branch _ (⟨false, 1⟩ : Slot) (by decide) (by decide)
  intro r hr
  rw [show options q014 [] (⟨false, 1⟩ : Slot) = [⟨.G, 43, 7⟩] by decide] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl
  exact n14_1

theorem exclude014 (chosen : Tile → Prop) : ¬ DegreeCover q014 chosen :=
  noCoverOfTrace n14_0 chosen
end ExactTileC90All
