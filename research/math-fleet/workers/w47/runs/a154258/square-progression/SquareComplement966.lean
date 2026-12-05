module
prelude
public import SquareCompleteMask
public import FoldedCoverage
import Init.Omega
import Init.RCases
@[expose] public section
namespace A154258.SquareProgression
open A154258.FiftyCore

theorem exceptional_of_mark {r : Nat} (h : exceptionalMask.testBit r=true) : Exceptional966 r := by
  simp only [exceptionalMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.symm)))

private theorem from_one_bit {P m r : Nat} (hr : r<m) (bit : (squareCover P m).testBit r=true) :
    ∃ p t, P.testBit p=true ∧ 2≤t ∧ t≤72 ∧ (p+(fibPair t).1^2)%m=r := by
  obtain ⟨row,member,j,_,hj,eq⟩ := sum_witness hr bit
  obtain ⟨p,hp,hmod⟩ := reduceBlocks_witness hj
  obtain ⟨i,hi,hrow⟩ := List.mem_map.mp member
  have hi' := List.mem_range.mp hi
  subst row
  refine ⟨p,i+2,hp,by omega,by omega,?_⟩
  change (j+(fibPair (i+2)).1^2)%m=r at eq
  simpa only [← Nat.mod_add_mod p m, hmod, Nat.mod_add_mod] using eq

theorem otherMarked {r : Nat} (hr : r<966) (ok : ¬ Exceptional966 r) :
    ∃ p t, primes.testBit p=true ∧ 2≤t ∧ t≤72 ∧ (p+(fibPair t).1^2)%966=r := by
  have full := coverage_bit hr completedMask
  simp only [Nat.testBit_or,Bool.or_eq_true] at full
  have bit : (squareCover primes 966).testBit r=true := by
    rcases full with h | h
    · exact h
    · exact (ok (exceptional_of_mark h)).elim
  exact from_one_bit hr bit

end A154258.SquareProgression
#print axioms A154258.SquareProgression.otherMarked
