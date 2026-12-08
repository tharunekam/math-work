import CappedPrime4004000Rank3
import Budget4004000Rank3

namespace A154258.Bits.Cert4004000.Basis.ExactCappedPrime4004000Rank3
open Multiplicity Capped

/-- Among all fixed prime bounds this precise integer is necessary and sufficient. -/
theorem least_uniform_budget (K : ℕ) :
    (∀ n : ℕ, 12≤n → n≤4004000 → Three n K) ↔ 3971141≤K := by
  constructor
  · intro h
    apply A154258.SharpPrimeBudgets.Budget4004000Rank3.necessary_budget
    intro n hl hu
    exact h n (by omega) hu
  · intro hk n hl hu
    obtain ⟨p,q,r,pq,pr,qr,hp,bp,hq,bq,hr,br⟩ := CappedPrime4004000Rank3.within_budget hl hu
    exact ⟨p,q,r,pq,pr,qr,hp,by omega,hq,by omega,hr,by omega⟩
#print axioms least_uniform_budget

end A154258.Bits.Cert4004000.Basis.ExactCappedPrime4004000Rank3
