prelude
import Support26407BCDEBeyondConclusion
import Support26407BCDEBeyondPPair
import Support26407BCDEBeyondQPair
import Support26407BCDEBeyond925RForcing
import Support26407BCDEBeyondThirtyNine

namespace Support26407BCDEBeyondFivePairs
open Support26407PredecessorForcing

/-- The exact two-level alternatives. The third first-stage prime has a
mandatory successor and the first two have two mutually exclusive successors. -/
def alternatives (V : List Nat) : Prop :=
  (92594535421 ∈ V ∧ 137437872127 ∉ V ∧ 225618225631 ∉ V ∧
    ((1804423130623 ∈ V ∧ 4541118036991 ∉ V) ∨
     (1804423130623 ∉ V ∧ 4541118036991 ∈ V))) ∨
  (92594535421 ∉ V ∧ 137437872127 ∈ V ∧ 225618225631 ∉ V ∧
    ((289075604863 ∈ V ∧ 370378118731 ∉ V) ∨
     (289075604863 ∉ V ∧ 370378118731 ∈ V))) ∨
  (92594535421 ∉ V ∧ 137437872127 ∉ V ∧ 225618225631 ∈ V ∧ 451236451261 ∈ V)

theorem from_core {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEFullChain.core ⊆ V) : alternatives V := by
  rcases Support26407BCDEBeyondConclusion.exactly_one h known with hp | hq | hr
  · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2,Support26407BCDEBeyondPPair.exclusive_pair h known hp.1⟩
  · exact Or.inr (Or.inl ⟨hq.1,hq.2.1,hq.2.2,Support26407BCDEBeyondQPair.exclusive_pair h known hq.2.1⟩)
  · exact Or.inr (Or.inr ⟨hr.1,hr.2.1,hr.2.2,Support26407BCDEBeyond925RForcing.force451236451261 h known hr.2.2⟩)

/-- From the original short Y support, absence of 10747903 forces 39 ordinary
primes, all 34 specified entries, the missing 11005767103, and five alternatives. -/
theorem from_initial {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (initial : Support26407PredecessorConclusion.initial .y ⊆ V) (absent : 10747903 ∉ V) :
    39 ≤ V.length ∧ Support26407BCDEFullChain.core ⊆ V ∧ 11005767103 ∉ V ∧ alternatives V := by
  have facts := Support26407BCDEFullChain.from_initial h initial absent
  exact ⟨Support26407BCDEBeyondThirtyNine.from_initial h initial absent,
    facts.1,facts.2,from_core h facts.1⟩

#print axioms from_core
#print axioms from_initial
end Support26407BCDEBeyondFivePairs
