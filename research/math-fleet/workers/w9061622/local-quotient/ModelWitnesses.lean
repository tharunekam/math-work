module

public import HostCubicBase
import all CubicCycleBoundary

public section

namespace Erdos552.HostCubic
open CubicCycleBoundary

/-- Host relation represented by the published adjacency table. -/
@[expose] def canonicalEdge {n : Nat} (v w : Fin n) : Prop := edge v.val w.val = true

private def initialFour {n : Nat} (h : 4 ≤ n) (i : Fin 4) : Fin n := ⟨i.val, by omega⟩

/-- The concrete 10- and 11-vertex examples satisfy the same graph predicates
as the abstract classification, including closure of the entire leave component. -/
theorem canonical_witnesses :
    (∃ c : Fin 4 → Fin 10, Injective c ∧ wholeLeave canonicalEdge c ∧ ∀ i, degreeThree canonicalEdge (c i)) ∧
    (∃ c : Fin 4 → Fin 11, Injective c ∧ wholeLeave canonicalEdge c ∧ ∀ i, degreeThree canonicalEdge (c i)) := by
  constructor
  · refine ⟨initialFour (by decide), ?_, ?_, ?_⟩
    · intro a b h
      exact Fin.ext (congrArg (fun z : Fin 10 => z.val) h)
    · unfold wholeLeave canonicalEdge
      decide
    · unfold degreeThree canonicalEdge
      set_option maxRecDepth 8192 in
      set_option maxHeartbeats 1000000 in decide
  · refine ⟨initialFour (by decide), ?_, ?_, ?_⟩
    · intro a b h
      exact Fin.ext (congrArg (fun z : Fin 11 => z.val) h)
    · unfold wholeLeave canonicalEdge
      decide
    · unfold degreeThree canonicalEdge
      set_option maxRecDepth 8192 in
      set_option maxHeartbeats 1000000 in decide

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.canonical_witnesses
