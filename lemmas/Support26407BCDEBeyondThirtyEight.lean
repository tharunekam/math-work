prelude
import Support26407BCDEBeyondThirtyEightRowsP
import Support26407BCDEBeyondThirtyEightRowsQ
import Support26407BCDEBeyondThirtyEightRowsR
import Support26407BCDEBeyondPPair
import Support26407BCDEBeyondSecondChoice

namespace Support26407BCDEBeyondThirtyEight
open Support26407PredecessorForcing Support26407BCDEBeyondSecond
open Support26407BCDEBeyondThirtyEightCriterion

/-- Each of the seven physical two-supplier choices has an empty singleton
window. Consequently every support extending the 34-member core has at least
38 distinct ordinary primes. -/
theorem from_core {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) : 38 ≤ V.length := by
  have bound {p q : Nat} (pv : p ∈ V) (qv : q ∈ V) (nd : (enlarged p ++ [q]).Nodup)
      (cert : Checked (enlarged p ++ [q])) : 38 ≤ V.length := by
    have result := two_more h (add_known (add_known known pv) qv) nd cert
    have size : (enlarged p ++ [q]).length = 36 := by
      simp [enlarged, Support26407BCDEBeyondFloor.core_length]
    change (enlarged p ++ [q]).length + 2 ≤ V.length at result
    rw [size] at result
    exact result
  rcases Support26407BCDEBeyondTriple.alternative h known with p | q | r
  · rcases Support26407BCDEBeyondPPair.exclusive_pair h known p with ⟨s, _⟩ | ⟨_, s⟩
    · exact bound p s (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsP.checked1804423130623
    · exact bound p s (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsP.checked4541118036991
  · obtain ⟨t, member, tv⟩ := Support26407BCDEBeyondSecondChoice.fromQ h known q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact bound q tv (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsQ.checked289075604863
    · exact bound q tv (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsQ.checked370378118731
  · obtain ⟨t, member, tv⟩ := Support26407BCDEBeyondSecondChoice.fromR h known r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact bound r tv (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsR.checked451236451261
    · exact bound r tv (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsR.checked740756237461
    · exact bound r tv (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsR.checked1481512583167

/-- The physical support and the original short Y-side assumptions already
imply the 38-prime bound. -/
theorem from_initial {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V) (absent : 10747903 ∉ V) :
    38 ≤ V.length :=
  from_core h (Support26407BCDEFullChain.from_initial h initial absent).1

#print axioms from_core
#print axioms from_initial
end Support26407BCDEBeyondThirtyEight
