import CappedBasis4082057Rank2
import BasisFailure4004000Rank2

namespace A154258.Bits.Cert4004000.Basis.ExactCappedBasis4082057Rank2
open Multiplicity Capped

/-- Exact final input of the initial interval covered using only this original prime basis. -/
theorem last_covered_prefix (N : ℕ) :
    (∀ n : ℕ, 7≤n → n≤N → Two n 4004000) ↔ N≤4082057 := by
  constructor
  · intro all
    by_contra! beyond
    exact A154258.SharpPrimeBudgets.BasisFailure4004000Rank2.failure (all 4082058 (by decide) (by omega))
  · intro last n hl hn
    exact CappedBasis4082057Rank2.within_budget hl (by omega)
#print axioms last_covered_prefix

end A154258.Bits.Cert4004000.Basis.ExactCappedBasis4082057Rank2
