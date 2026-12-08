import CappedBasis2063080Rank1
import BasisFailure2000000Rank1

namespace A154258.Bits.Cert4004000.Basis.ExactCappedBasis2063080Rank1
open Multiplicity Capped

/-- Exact final input of the initial interval covered using only this original prime basis. -/
theorem last_covered_prefix (N : ℕ) :
    (∀ n : ℕ, 5≤n → n≤N → One n 2000000) ↔ N≤2063080 := by
  constructor
  · intro all
    by_contra! beyond
    exact A154258.SharpPrimeBudgets.BasisFailure2000000Rank1.failure (all 2063081 (by decide) (by omega))
  · intro last n hl hn
    exact CappedBasis2063080Rank1.within_budget hl (by omega)
#print axioms last_covered_prefix

end A154258.Bits.Cert4004000.Basis.ExactCappedBasis2063080Rank1
