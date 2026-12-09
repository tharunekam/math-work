prelude
import Support26407BCDEBeyondTripleRow
import Support26407BCDEBeyondFloor

namespace Support26407BCDEBeyondTriple
open Support26407PredecessorForcing Support26407BCDEBeyondFloor

/-- Beyond the 34 ordinary primes, at least one of these three further integers occurs.
No additional exclusion or choice of the other mask bits is assumed. -/
theorem alternative {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : core ⊆ V) : 92594535421 ∈ V ∨ 137437872127 ∈ V ∨ 225618225631 ∈ V := by
  by_cases a : 92594535421 ∈ V
  · exact Or.inl a
  by_cases b : 137437872127 ∈ V
  · exact Or.inr (Or.inl b)
  by_cases c : 225618225631 ∈ V
  · exact Or.inr (Or.inr c)
  apply False.elim
  apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyondTripleRow.checked
    h.distinct (by decide +kernel) known _ h.binaryFloor h.otherFloor h.ordinary h.child h.unique
    h.seedExclusive h.binaryCongruence h.squareFree h.balance
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact a
  · exact b
  · exact c

#print axioms alternative
end Support26407BCDEBeyondTriple
