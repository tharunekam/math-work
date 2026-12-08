import CappedBasis4155484Rank1
import BasisFailure4004000Rank1

namespace A154258.Bits.Cert4004000.Basis.ExactCappedBasis4155484Rank1
open Multiplicity Capped

/-- Exact final input of the initial interval covered using only this original prime basis. -/
theorem last_covered_prefix (N : ℕ) :
    (∀ n : ℕ, 5≤n → n≤N → One n 4004000) ↔ N≤4155484 := by
  constructor
  · intro all
    by_contra! beyond
    exact A154258.SharpPrimeBudgets.BasisFailure4004000Rank1.failure (all 4155485 (by decide) (by omega))
  · intro last n hl hn
    exact CappedBasis4155484Rank1.within_budget hl (by omega)
#print axioms last_covered_prefix

end A154258.Bits.Cert4004000.Basis.ExactCappedBasis4155484Rank1
