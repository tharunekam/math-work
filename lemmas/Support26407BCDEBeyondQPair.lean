prelude
import Support26407BCDEBeyondSecondChoice

namespace Support26407BCDEBeyondQPair
open Support26407PredecessorForcing Support26407BCDEBeyondFloor

/-- The two secondary candidates both supply 2258403163. A physical support
contains exactly one when it contains 137437872127. -/
theorem exclusive_pair {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : core ⊆ V) (chosen : 137437872127 ∈ V) :
    (289075604863 ∈ V ∧ 370378118731 ∉ V) ∨
    (289075604863 ∉ V ∧ 370378118731 ∈ V) := by
  have exclude (a : 289075604863 ∈ V) (b : 370378118731 ∈ V) : False := by
    have shared := h.unique 2258403163 (known (by decide +kernel))
      289075604863 a 370378118731 b (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : 289075604863 ≠ 370378118731) shared
  obtain ⟨q, member, present⟩ := Support26407BCDEBeyondSecondChoice.fromQ h known chosen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact Or.inl ⟨present, exclude present⟩
  · exact Or.inr ⟨fun a => exclude a present, present⟩

#print axioms exclusive_pair
end Support26407BCDEBeyondQPair
