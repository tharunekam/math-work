import CappedBasis2028970Rank3
import BasisFailure2000000Rank3

namespace A154258.Bits.Cert4004000.Basis.ExactCappedBasis2028970Rank3
open Multiplicity Capped

/-- Exact final input of the initial interval covered using only this original prime basis. -/
theorem last_covered_prefix (N : ℕ) :
    (∀ n : ℕ, 12≤n → n≤N → Three n 2000000) ↔ N≤2028970 := by
  constructor
  · intro all
    by_contra! beyond
    exact A154258.SharpPrimeBudgets.BasisFailure2000000Rank3.failure (all 2028971 (by decide) (by omega))
  · intro last n hl hn
    exact CappedBasis2028970Rank3.within_budget hl (by omega)
#print axioms last_covered_prefix

end A154258.Bits.Cert4004000.Basis.ExactCappedBasis2028970Rank3
