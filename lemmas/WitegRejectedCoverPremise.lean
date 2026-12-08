import WitegRejectedCover
import Mathlib.Data.Nat.Prime.Defs

namespace WitegRejectedCover
open WitegForest

/-- The full right-hand side of WitegRegisteredH3Candidate.RejectedSearches. -/
theorem registered_premise_of_rows (closed : RowsClosed) :
    ∀ w : ℕ, 2626 ≤ w → w ≤ 24989 → w.Prime → w % 4 = 1 →
      WitegMaskTables.kept w = false →
      ∃ e : ℕ, e ≤ 53 ∧
        ((searchMode w e .ordinary).unresolved = 0 ∨
         (searchMode w e .sixHoles).unresolved = 0) := by
  intro w lo _hi _prime residue rejected
  exact of_rows closed lo residue rejected

#print axioms registered_premise_of_rows
end WitegRejectedCover
