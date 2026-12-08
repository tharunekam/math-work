import CappedPrime4004000Rank1
import Budget4004000Rank1

namespace A154258.Bits.Cert4004000.Basis.ExactCappedPrime4004000Rank1
open Multiplicity Capped

/-- Among all fixed prime bounds this precise integer is necessary and sufficient. -/
theorem least_uniform_budget (K : ℕ) :
    (∀ n : ℕ, 5≤n → n≤4004000 → One n K) ↔ 3814373≤K := by
  constructor
  · intro h
    apply A154258.SharpPrimeBudgets.Budget4004000Rank1.necessary_budget
    intro n hl hu
    exact h n (by omega) hu
  · intro hk n hl hu
    obtain ⟨p,hp,bp⟩ := CappedPrime4004000Rank1.within_budget hl hu
    exact ⟨p,hp,by omega⟩
#print axioms least_uniform_budget

end A154258.Bits.Cert4004000.Basis.ExactCappedPrime4004000Rank1
