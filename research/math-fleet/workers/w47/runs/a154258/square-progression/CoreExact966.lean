module
prelude
public import SquareComplement966
public import SquareCoreLeast
import Init.Classical
import Init.RCases
@[expose] public section
namespace A154258.SquareProgression

theorem exactly_five_core {r : Nat} (hr : r<966) : (¬ CoreSquareRep 966 r) ↔ Exceptional966 r := by
  constructor
  · intro absent
    apply Classical.byContradiction
    intro ok
    obtain ⟨p,t,hm,ht,_,eq⟩ := otherMarked hr ok
    exact absent ⟨p,t,⟨(marks_small hm).1,marks_factorization hm⟩,ht,eq⟩
  · rcases five_core_classes with ⟨h₁,h₂,h₃,h₄,h₅⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅

end A154258.SquareProgression
#print axioms A154258.SquareProgression.exactly_five_core
