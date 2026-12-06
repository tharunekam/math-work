import WinningPrimes44
import LowerOrdinary44

namespace A154258.Exact44

theorem least_ordinary_0 :
    (∃ p t : Nat, p.Prime ∧ Odd p ∧ 1<t ∧ (Odd (Nat.fib 44) ∨ Odd (Nat.fib t)) ∧
      p+Nat.fib 44+Nat.fib t^2=47996238496254253721858347293221335345021379475185141587281257) ∧
    ∀ p s t : Nat, p.Prime → Odd p → 1<s → 1<t → (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) →
      p+Nat.fib s+Nat.fib t^2=47996238496254253721858347293221335345021379475185141587281257 → 44≤s := by
  obtain ⟨eqn,odd,eligible⟩ := A154258.Lower44.winning_identity_0
  exact ⟨⟨47996238496254253721857327101856663269864828930667779004863499,95,A154258.Winning44.winning_0,odd,by decide,Or.inl eligible,eqn⟩,
    fun _ _ _ hp ho hs ht he h => A154258.Lower44.no_earlier_0 hp ho hs ht he h⟩

theorem least_ordinary_1 :
    (∃ p t : Nat, p.Prime ∧ Odd p ∧ 1<t ∧ (Odd (Nat.fib 44) ∨ Odd (Nat.fib t)) ∧
      p+Nat.fib 44+Nat.fib t^2=153890785383790923831110635019927925892112655567638002234354832598218086206257) ∧
    ∀ p s t : Nat, p.Prime → Odd p → 1<s → 1<t → (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) →
      p+Nat.fib s+Nat.fib t^2=153890785383790923831110635019927925892112655567638002234354832598218086206257 → 44≤s := by
  obtain ⟨eqn,odd,eligible⟩ := A154258.Lower44.winning_identity_1
  exact ⟨⟨153890785383790923831110635019927925892112655567638002234196418430247710346899,50,A154258.Winning44.winning_1,odd,by decide,Or.inl eligible,eqn⟩,
    fun _ _ _ hp ho hs ht he h => A154258.Lower44.no_earlier_1 hp ho hs ht he h⟩

end A154258.Exact44
#print axioms A154258.Exact44.least_ordinary_0
#print axioms A154258.Exact44.least_ordinary_1
