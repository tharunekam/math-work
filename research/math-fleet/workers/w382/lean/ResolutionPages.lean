import ResolutionBridge

namespace Erdos142Interval90.Resolution

open Std.Sat

def earlier (index : Nat) (table : Nat → Clause) (j : Nat) : Clause :=
  if j < index then table j else taut

/-- The incoming clause must be exactly the chain resolvent of earlier rows. An
out-of-range reference contributes the fixed tautology. -/
def checkedAt (table : Nat → Clause) (parents : Nat → List Nat) (i : Nat) : Bool :=
  derive (earlier i table) (parents i) == table i

theorem append_checked {v : Valuation} {table : Nat → Clause} {parents : Nat → List Nat}
    {first stop : Nat} (prior : ∀ i < first, Sat v (table i))
    (checked : ∀ i, first ≤ i → i < stop → checkedAt table parents i = true) :
    ∀ i < stop, Sat v (table i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro bound
    by_cases old : i < first
    · exact prior i old
    · have step : derive (earlier i table) (parents i) = table i :=
        beq_iff_eq.mp (checked i (by omega) bound)
      rw [←step]
      apply derive_sat
      intro j
      by_cases before : j < i
      · simpa [earlier,before] using ih j before (by omega)
      · simpa [earlier,before] using taut_sat v

theorem extend_page {v : Valuation} {table : Nat → Clause} {parents : Nat → List Nat}
    {offset length : Nat} (prior : ∀ i < offset, Sat v (table i))
    (ok : (List.range length).all (fun j => checkedAt table parents (offset+j)) = true) :
    ∀ i < offset+length, Sat v (table i) := by
  apply append_checked prior
  intro i low high
  have p := List.all_eq_true.mp ok (i-offset) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le low] using p

theorem original_prefix {v : Valuation} {f : CNF Nat} (assignment : f.eval v = true)
    (table : Nat → Clause) {n : Nat} (bounded : n ≤ f.clauses.size)
    (original : ∀ i < n, table i = fromFormula f i) : ∀ i < n, Sat v (table i) := by
  intro i hi
  have pos : i < f.clauses.size := Nat.lt_of_lt_of_le hi bounded
  have satisfied := Array.all_eq_true.mp assignment i pos
  rw [original i hi]
  simpa [fromFormula,pos] using encode_clause_sat v f.clauses[i] satisfied

#print axioms append_checked
#print axioms extend_page
#print axioms original_prefix
end Erdos142Interval90.Resolution
