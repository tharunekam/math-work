module
prelude
public import StarQuota
public section
namespace Erdos132.StarDecision

/-- A successful table entry gives a bounded index with exactly the row being matched. -/
theorem matched_index (bank : Array (List Cell)) (r : Row)
    (cover : ∃ (j : Nat) (c : List Cell), bank[j]?=some c ∧ Matches c r) :
    ∃ i : Fin bank.size, Matches bank[i.val] r := by
  obtain ⟨j,c,hit,agree⟩ := cover
  obtain ⟨bound,equal⟩ := Array.getElem?_eq_some_iff.mp hit
  exact ⟨⟨j,bound⟩,equal.symm ▸ agree⟩

end Erdos132.StarDecision
#print axioms Erdos132.StarDecision.matched_index
