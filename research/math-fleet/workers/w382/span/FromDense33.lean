import Dense33Complete
import SpanReduction

namespace Erdos142Interval90.SpanReduction
open FourTermInterval FourTermInterval.Endpoint

theorem upper78 (cap : InitialCap) : Upper 78 40 := by
  intro s free
  apply Nat.le_of_not_lt
  intro large
  obtain ⟨_,_,left,right,_⟩ := overlap_profile cap (d:=33) (by decide) free large
  exact Dense33.incompatible free left right

theorem up_to78 (cap : InitialCap) {n : Nat} (width : n ≤ 78) : Upper n 40 :=
  shorter width (upper78 cap)

/-- The span-78 case follows from the forced progression in the two dense fringes. -/
theorem remaining_twelve (cap : InitialCap) (width32 : Upper 32 18)
    (exclude : ∀ d, 34 ≤ d → d ≤ 45 → ∀ s, Free s (45+d) → SpanCase s d → False) :
    Upper 90 40 := by
  apply stitch cap width32
  intro d lo hi s free shape
  by_cases h : d = 33
  · subst d
    obtain ⟨_,_,_,left,right,_⟩ := shape
    exact Dense33.incompatible free left right
  · exact exclude d (by omega) hi s free shape

#print axioms upper78
#print axioms up_to78
#print axioms remaining_twelve
end Erdos142Interval90.SpanReduction
