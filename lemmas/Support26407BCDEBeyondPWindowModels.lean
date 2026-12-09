prelude
import Support26407BCDEBeyondPWindowStructure

namespace Support26407BCDEBeyondPWindowModels
open Support26407BCDEBeyondPWindow Support26407BCDEBeyondPWindowStructure

/-- The P-arm premises with integer exceptional factors relaxed to rational
factors above the same floor. The structural support conditions use seed 2. -/
structure Model (V : List Nat) (x d : Nat) : Prop where
  shape : Shape V
  balance : RationalBalance V x d
  initial : Support26407PredecessorConclusion.initial .y ⊆ V
  middleAbsent : 10747903 ∉ V
  laterAbsent : 11005767103 ∉ V
  selected : 92594535421 ∈ V

private theorem subset_of_all {K V : List Nat}
    (h : K.all (fun p => decide (p∈V)) = true) : K ⊆ V :=
  fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

/-- Both exclusive alternatives occur under the rational relaxation. -/
theorem both_branches :
    (∃ V x d, Model V x d ∧ 1804423130623 ∈ V ∧ 4541118036991 ∉ V) ∧
    (∃ V x d, Model V x d ∧ 1804423130623 ∉ V ∧ 4541118036991 ∈ V) := by
  refine ⟨⟨setA,xA,dA,?_,branchA.2.2.1,branchA.2.2.2.1⟩,
    ⟨setB,xB,dB,?_,branchB.2.2.2.1,branchB.2.2.1⟩⟩
  · exact ⟨shapeA,balanceA,subset_of_all (by decide +kernel), by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨shapeB,balanceB,subset_of_all (by decide +kernel), by decide +kernel,
      by decide +kernel, by decide +kernel⟩

#print axioms both_branches
end Support26407BCDEBeyondPWindowModels
