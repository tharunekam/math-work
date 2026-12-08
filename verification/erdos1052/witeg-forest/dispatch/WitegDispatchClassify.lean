prelude
import WitegGenuineDispatch
namespace WitegDispatchClassify
open WitegForest WitegGenuineDispatch

theorem remaining (c : Config) (s : State) (below : s.ratio.lt target = true)
    (top : (Fraction.product [s.ratio,c.base,terminalCap c (lowerAt s),capacity c (lowerAt s) s.tags]).lt target=false) :
    dispatch c s=.cutoff ∨ ∃cs,dispatch c s=.children cs := by
  unfold dispatch
  rw [below]
  simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
  rw [top]
  simp only [Bool.false_eq_true,↓reduceIte]
  by_cases hit : (if c.residue then 2*lowerAt s > 4*c.Z-1 else lowerAt s ≥ c.Z)
  · rw [if_pos hit]
    exact Or.inl rfl
  · rw [if_neg hit]
    exact Or.inr ⟨_,rfl⟩

#print axioms remaining
end WitegDispatchClassify
