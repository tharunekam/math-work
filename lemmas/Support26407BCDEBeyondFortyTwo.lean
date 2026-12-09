prelude
import Support26407BCDEBeyondFortyInduction
import Support26407BCDEBeyondPPair
import Support26407BCDEBeyondSecondChoice
import Support26407BCDEBeyondFortyTwoRow1804423130623
import Support26407BCDEBeyondFortyTwoRow4541118036991
import Support26407BCDEBeyondFortyTwoRow289075604863
import Support26407BCDEBeyondFortyTwoRow370378118731
import Support26407BCDEBeyondFortyTwoRow451236451261
import Support26407BCDEBeyondFortyTwoRow740756237461
import Support26407BCDEBeyondFortyTwoRow1481512583167

namespace Support26407BCDEBeyondFortyTwo
open Support26407BCDEBeyondForty
open Support26407PredecessorForcing Support26407BCDEBeyondSecond

/-- All seven physical two-supplier cores have a depth-five minimum-prime certificate.
Each has at least six ordinary entries outside its 36 named primes. -/
theorem from_core {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) : 42 ≤ V.length := by
  have bound {p q : Nat} (pv : p ∈ V) (qv : q ∈ V) (nd : (enlarged p ++ [q]).Nodup)
      (cert : Tree (enlarged p ++ [q]) 5) : 42 ≤ V.length := by
    have result := sound h (add_known (add_known known pv) qv) nd cert
    have size : (enlarged p ++ [q]).length = 36 := by
      simp [enlarged, Support26407BCDEBeyondFloor.core_length]
    change (enlarged p ++ [q]).length + 6 ≤ V.length at result
    rw [size] at result
    exact result
  rcases Support26407BCDEBeyondTriple.alternative h known with p | q | r
  · rcases Support26407BCDEBeyondPPair.exclusive_pair h known p with ⟨s, _⟩ | ⟨_, s⟩
    · exact bound p s (by decide +kernel) Support26407BCDEBeyondFortyTwoRow1804423130623.certified
    · exact bound p s (by decide +kernel) Support26407BCDEBeyondFortyTwoRow4541118036991.certified
  · obtain ⟨t, member, tv⟩ := Support26407BCDEBeyondSecondChoice.fromQ h known q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact bound q tv (by decide +kernel) Support26407BCDEBeyondFortyTwoRow289075604863.certified
    · exact bound q tv (by decide +kernel) Support26407BCDEBeyondFortyTwoRow370378118731.certified
  · obtain ⟨t, member, tv⟩ := Support26407BCDEBeyondSecondChoice.fromR h known r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact bound r tv (by decide +kernel) Support26407BCDEBeyondFortyTwoRow451236451261.certified
    · exact bound r tv (by decide +kernel) Support26407BCDEBeyondFortyTwoRow740756237461.certified
    · exact bound r tv (by decide +kernel) Support26407BCDEBeyondFortyTwoRow1481512583167.certified

/-- The physical support and the original short Y-side assumptions already
imply the 42-prime bound. -/
theorem from_initial {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V) (absent : 10747903 ∉ V) :
    42 ≤ V.length :=
  from_core h (Support26407BCDEFullChain.from_initial h initial absent).1

#print axioms from_core
#print axioms from_initial
end Support26407BCDEBeyondFortyTwo
