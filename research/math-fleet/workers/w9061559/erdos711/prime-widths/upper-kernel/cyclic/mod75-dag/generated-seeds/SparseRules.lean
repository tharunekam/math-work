prelude
import BitmaskRules

namespace CyclicHall.RowDAG.Cert

/-- The literal take proof need mention only options within the remaining
budget. The Boolean cover discharges every other option by the budget rule.
Use kernel `decide`, not `native_decide`, for concrete cover checks. -/
theorem takeSparse {r x n : Nat} {rest : List (List Nat)}
    {row kept : List Nat}
    (cover : row.all (fun t => !(allow r (x ||| t)) || decide (t ∈ kept)) = true)
    (ok : ∀ t ∈ kept, Judg r rest n (x ||| t)) :
    ∀ t ∈ row, Judg r rest n (x ||| t) := by
  intro t ht
  have hh := (List.all_eq_true.mp cover) t ht
  by_cases ha : allow r (x ||| t) = true
  · have hm : t ∈ kept := by simpa [ha] using hh
    exact ok t hm
  · exact .budget ha

#print axioms takeSparse
end CyclicHall.RowDAG.Cert
