import E128Session1a4f.Numeric.Pilot031
import E128Session1a4f.Numeric.Pilot049

/- Literal signed-path type guards generated independently from the frozen rational tree. -/
namespace E128Session1a4f.Hosted.PilotExpected
open E128Session1a4f.Compact
open E128Session1a4f.Numeric
open scoped BigOperators

def system031 : LinearSystem 29 := (((((((baseSystem).append (tab [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]) (20)).append (tab [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]) (20)).append (tab [-1, -1, -1, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, 0]) (-20)).append (tab [0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0, -1, 0, 0]) (-20)).append (tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]) (20)).append (tab [0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1]) (20)).append (tab [-1, -1, -1, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, -1]) (-20)
theorem system031_exact : system031 = Pilot031.system := rfl
theorem checked031_exact : CheckLeaf system031 graph Pilot031.data := Pilot031.checked
theorem conditional031_exact (w : Fin 14 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : system031.Holds w) :
    ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i, t i) = (∑ i, w i) / 2 ∧
      (∑ i, ∑ j, (graph.adj i j : ℝ) * t i * t j) ≤ (∑ i, w i)^2 / 25 :=
  Pilot031.conditional w hw hs

def system049 : LinearSystem 38 := ((((((((((((((((baseSystem).append (tab [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]) (20)).append (tab [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]) (20)).append (tab [-1, -1, -1, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, 0]) (-20)).append (tab [0, 0, 0, 0, -1, -1, -1, -1, -1, 0, 0, -1, 0, 0]) (-20)).append (tab [0, -1, -1, -1, -1, -1, 0, 0, 0, 0, -1, 0, 0, -1]) (-20)).append (tab [0, -1, -1, -1, -1, -1, 0, 0, 0, 0, -1, -1, 0, -1]) (-20)).append (tab [-1, -1, -1, 0, 0, -1, 0, 0, 0, -1, -1, 0, -1, -1]) (-20)).append (tab [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]) (20)).append (tab [-1, -1, -1, 0, 0, 0, 0, -1, 0, -1, -1, 0, -1, -1]) (-20)).append (tab [0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]) (20)).append (tab [1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1]) (20)).append (tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1]) (20)).append (tab [-1, -1, -1, 0, -1, 0, 0, -1, 0, -1, -1, 0, -1, -1]) (-20)).append (tab [0, 0, 0, 0, 0, 0, 0, 0, 0, 493443, 0, 0, 0, 0]) (1475840)).append (tab [0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1]) (20)).append (tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0]) (20)
theorem system049_exact : system049 = Pilot049.system := rfl
theorem checked049_exact : CheckLeaf system049 graph Pilot049.data := Pilot049.checked
theorem conditional049_exact (w : Fin 14 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : system049.Holds w) :
    ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i, t i) = (∑ i, w i) / 2 ∧
      (∑ i, ∑ j, (graph.adj i j : ℝ) * t i * t j) ≤ (∑ i, w i)^2 / 25 :=
  Pilot049.conditional w hw hs

end E128Session1a4f.Hosted.PilotExpected
