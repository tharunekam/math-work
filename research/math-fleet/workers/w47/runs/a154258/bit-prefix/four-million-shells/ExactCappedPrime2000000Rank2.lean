import CappedPrime2000000Rank2
import Budget2000000Rank2

namespace A154258.Bits.Cert4004000.Basis.ExactCappedPrime2000000Rank2
open Multiplicity Capped

/-- Among all fixed prime bounds this precise integer is necessary and sufficient. -/
theorem least_uniform_budget (K : ℕ) :
    (∀ n : ℕ, 7≤n → n≤2000000 → Two n K) ↔ 1951489≤K := by
  constructor
  · intro h
    apply A154258.SharpPrimeBudgets.Budget2000000Rank2.necessary_budget
    intro n hl hu
    exact h n (by omega) hu
  · intro hk n hl hu
    obtain ⟨p,q,pq,hp,bp,hq,bq⟩ := CappedPrime2000000Rank2.within_budget hl hu
    exact ⟨p,q,pq,hp,by omega,hq,by omega⟩
#print axioms least_uniform_budget

end A154258.Bits.Cert4004000.Basis.ExactCappedPrime2000000Rank2
