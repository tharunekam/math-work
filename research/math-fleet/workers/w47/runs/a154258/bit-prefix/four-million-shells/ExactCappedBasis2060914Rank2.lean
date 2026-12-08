import CappedBasis2060914Rank2
import BasisFailure2000000Rank2

namespace A154258.Bits.Cert4004000.Basis.ExactCappedBasis2060914Rank2
open Multiplicity Capped

/-- Exact final input of the initial interval covered using only this original prime basis. -/
theorem last_covered_prefix (N : ℕ) :
    (∀ n : ℕ, 7≤n → n≤N → Two n 2000000) ↔ N≤2060914 := by
  constructor
  · intro all
    by_contra! beyond
    exact A154258.SharpPrimeBudgets.BasisFailure2000000Rank2.failure (all 2060915 (by decide) (by omega))
  · intro last n hl hn
    exact CappedBasis2060914Rank2.within_budget hl (by omega)
#print axioms last_covered_prefix

end A154258.Bits.Cert4004000.Basis.ExactCappedBasis2060914Rank2
