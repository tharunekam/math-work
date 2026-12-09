prelude
import Support26407BCDEBeyondPPairRow
import Support26407BCDEBeyondConclusion

namespace Support26407BCDEBeyondPPair
open Support26407PredecessorForcing Support26407PackingMass
open Support26407BCDEBeyondSecond

/-- With 92594535421 selected, exactly one of two further primes is present.
The reciprocal bound excludes absence of both. Their joint Euler excess
excludes presence of both. -/
theorem exclusive_pair {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEFullChain.core ⊆ V) (selected : 92594535421 ∈ V) :
    (1804423130623 ∈ V ∧ 4541118036991 ∉ V) ∨
    (1804423130623 ∉ V ∧ 4541118036991 ∈ V) := by
  have base : enlarged 92594535421 ⊆ V := add_known known selected
  by_cases a : 1804423130623 ∈ V
  · apply Or.inl
    refine ⟨a, ?_⟩
    intro b
    have hf : 0 < exceptionalFloor := by decide +kernel
    apply Repeated41TailEulerOvershoot.excess (Nat.lt_of_lt_of_le hf h.binaryFloor)
      (Nat.lt_of_lt_of_le hf h.otherFloor) V
      (enlarged 92594535421 ++ [1804423130623,4541118036991])
      (fun p hp => Nat.lt_trans Nat.zero_lt_one (h.ordinary p hp).1.1)
      (by decide +kernel) (add_known (add_known base a) b) (by decide +kernel) h.balance
  · apply Or.inr
    refine ⟨a, ?_⟩
    by_cases b : 4541118036991 ∈ V
    · exact b
    · apply False.elim
      apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyondPPairRow.checked
        h.distinct (by decide +kernel) base _ h.binaryFloor h.otherFloor h.ordinary h.child h.unique
        h.seedExclusive h.binaryCongruence h.squareFree h.balance
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact a
      · exact b

theorem from_initial {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V)
    (absent : 10747903 ∉ V) (selected : 92594535421 ∈ V) :
    (1804423130623 ∈ V ∧ 4541118036991 ∉ V) ∨
    (1804423130623 ∉ V ∧ 4541118036991 ∈ V) :=
  exclusive_pair h (Support26407BCDEFullChain.from_initial h initial absent).1 selected

#print axioms exclusive_pair
#print axioms from_initial
end Support26407BCDEBeyondPPair
