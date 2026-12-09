prelude
import Support26407PredecessorConclusion
import Support26407BCDEPhysical
import Support26407BCDESuccessor

namespace Support26407BCDEFromInitial
open Support26407DirectMasks Support26407PredecessorForcing Support26407PredecessorConclusion

/-- On the Y arm, the short initial list and the absence of 10747903 fix all
six named statuses and force the additional prime 90424351 into the support. -/
theorem y_no_10747903 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : initial .y ⊆ V) (absent : 10747903 ∉ V) :
    (names .y).filter (fun p => V.contains p) = [13520383,13676287,13770751,16777183] ∧
    13520383 ∈ V ∧ 13676287 ∈ V ∧ 13770751 ∈ V ∧ 16777183 ∈ V ∧
    33554167 ∉ V ∧ 90424351 ∈ V := by
  obtain ⟨row,b,c,d,e,f⟩ := Support26407BCDEPhysical.of_named_intersection
    (named_intersection .y h known) absent
  exact ⟨row,b,c,d,e,f,
    Support26407BCDESuccessor.force90424351 h (anchors_from_initial .y h known) b c d e⟩

/-- Every physical Y support contains at least one of these two primes. -/
theorem y_first_or_successor {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : initial .y ⊆ V) : 10747903 ∈ V ∨ 90424351 ∈ V := by
  by_cases first : 10747903 ∈ V
  · exact Or.inl first
  · obtain ⟨_,_,_,_,_,_,successor⟩ := y_no_10747903 h known first
    exact Or.inr successor

#print axioms y_no_10747903
#print axioms y_first_or_successor
end Support26407BCDEFromInitial
