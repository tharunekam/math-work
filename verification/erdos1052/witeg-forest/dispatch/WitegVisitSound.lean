prelude
import WitegDispatchCases
import WitegDispatchClassify
import WitegBalanceLower

namespace WitegVisitSound
open WitegForest WitegGenuineDispatch

/-- The generic search traversal, with its genuine child and lower test discharged. -/
theorem excludes (c : Config) {z m d : Nat} (stripped : Nat→Nat)
    (strict : d<m) (hw : 2≤c.w) (hz : c.Z≤z) (residue : c.residue=true → z%3=2)
    (top : ∀s ps, Live c z m d stripped s ps →
      (Fraction.product [s.ratio,c.base,terminalCap c (lowerAt s),capacity c (lowerAt s) s.tags]).lt target=false)
    (depth : Nat) (start : State) (zero : (visit c depth start).unresolved=0) :
    ¬∃ps,Live c z m d stripped start ps := by
  let P : State→Prop := fun s => ∃ps,Live c z m d stripped s ps
  have remaining (s : State) (h : P s) : dispatch c s=.cutoff ∨ ∃cs,dispatch c s=.children cs := by
    obtain ⟨ps,live⟩ := h
    have below : s.ratio.lt target=true := WitegBalance.below_target live.balance strict (by decide)
    exact WitegDispatchClassify.remaining c s below (top s ps live)
  have child (s : State) (h : P s) (cs) (eq : dispatch c s=.children cs) :
      ∃t,some t∈cs ∧ P t := by
    obtain ⟨ps,live⟩ := h
    obtain ⟨t,ht,_,_,next⟩ := child_exists live strict hw hz residue eq
    exact ⟨t,ht,_,next⟩
  exact WitegDispatchCases.closed (dispatch c) P remaining child depth start zero

#print axioms excludes
end WitegVisitSound
