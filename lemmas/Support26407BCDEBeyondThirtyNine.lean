prelude
import Support26407BCDEBeyondThirtyEight
import Support26407BCDEBeyondThirtyNineCriterion
import Support26407BCDEBeyondThirtyNineRow1804423130623
import Support26407BCDEBeyondThirtyNineRow4541118036991
import Support26407BCDEBeyondThirtyNineRow289075604863
import Support26407BCDEBeyondThirtyNineRow370378118731
import Support26407BCDEBeyondThirtyNineRow451236451261
import Support26407BCDEBeyondThirtyNineRow740756237461
import Support26407BCDEBeyondThirtyNineRow1481512583167

namespace Support26407BCDEBeyondThirtyNine
open Support26407PredecessorForcing Support26407BCDEBeyondSecond
open Support26407BCDEBeyondThirtyEightCriterion

/-- None of the seven 36-member cores can have a two-element remainder. The
smaller remaining prime would have to belong to a verified list, but each
listed extension still requires two more distinct support primes. -/
theorem from_core {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) : 39 ≤ V.length := by
  have bound {p q : Nat} (pv : p ∈ V) (qv : q ∈ V) (nd : (enlarged p ++ [q]).Nodup)
      (cert : Checked (enlarged p ++ [q])) {good divisors : List Nat}
      (pairs : Support26407BCDEBeyondThirtyNineBox.Checked (enlarged p ++ [q]) good divisors)
      (next : ∀ z ∈ good, Checked ((enlarged p ++ [q]) ++ [z])) : 39 ≤ V.length := by
    have result := Support26407BCDEBeyondThirtyNineCriterion.three_more h
      (add_known (add_known known pv) qv) nd cert pairs next
    have size : (enlarged p ++ [q]).length = 36 := by
      simp [enlarged, Support26407BCDEBeyondFloor.core_length]
    change (enlarged p ++ [q]).length + 3 ≤ V.length at result
    rw [size] at result
    exact result
  rcases Support26407BCDEBeyondTriple.alternative h known with p | q | r
  · rcases Support26407BCDEBeyondPPair.exclusive_pair h known p with ⟨s, _⟩ | ⟨_, s⟩
    · exact bound p s (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsP.checked1804423130623
        Support26407BCDEBeyondThirtyNineRow1804423130623.window (@Support26407BCDEBeyondThirtyNineRow1804423130623.extension)
    · exact bound p s (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsP.checked4541118036991
        Support26407BCDEBeyondThirtyNineRow4541118036991.window (@Support26407BCDEBeyondThirtyNineRow4541118036991.extension)
  · obtain ⟨t, member, tv⟩ := Support26407BCDEBeyondSecondChoice.fromQ h known q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact bound q tv (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsQ.checked289075604863
        Support26407BCDEBeyondThirtyNineRow289075604863.window (@Support26407BCDEBeyondThirtyNineRow289075604863.extension)
    · exact bound q tv (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsQ.checked370378118731
        Support26407BCDEBeyondThirtyNineRow370378118731.window (@Support26407BCDEBeyondThirtyNineRow370378118731.extension)
  · obtain ⟨t, member, tv⟩ := Support26407BCDEBeyondSecondChoice.fromR h known r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact bound r tv (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsR.checked451236451261
        Support26407BCDEBeyondThirtyNineRow451236451261.window (@Support26407BCDEBeyondThirtyNineRow451236451261.extension)
    · exact bound r tv (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsR.checked740756237461
        Support26407BCDEBeyondThirtyNineRow740756237461.window (@Support26407BCDEBeyondThirtyNineRow740756237461.extension)
    · exact bound r tv (by decide +kernel) Support26407BCDEBeyondThirtyEightRowsR.checked1481512583167
        Support26407BCDEBeyondThirtyNineRow1481512583167.window (@Support26407BCDEBeyondThirtyNineRow1481512583167.extension)

/-- The physical support and the original short Y-side assumptions already
imply the 39-prime bound. -/
theorem from_initial {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V) (absent : 10747903 ∉ V) :
    39 ≤ V.length :=
  from_core h (Support26407BCDEFullChain.from_initial h initial absent).1

#print axioms from_core
#print axioms from_initial
end Support26407BCDEBeyondThirtyNine
