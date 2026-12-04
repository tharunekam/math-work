import SignedCoinContradiction
import CorridorInduction

namespace IndependentCoins489584.RootAssembly

open OMA.S_mo_489584 OMA.CoinMaximum489584
open IndependentCoins489584.OneSided

/-- Final assembly interface for the exact original hypotheses. Its two
    remaining certificate premises are the normalized room bound and the
    actual budget-preserving gate at every admissible first-departure state.
    No existence of either certificate is asserted by this theorem. -/
theorem classification_of_budgeted_steps {S : Set ℕ}
    (hpos : ∀ a∈S, 0<a)
    (hg : ∀ a∈S, ∃ b∈S, a<b ∧ b≤2*a)
    (hgap : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c) (hu : UniqueSSR S)
    (room : ℕ → ℕ → ℚ)
    (hroom : ∀ h s : ℕ, 1≤h → requiredDepth h ≤ s → room h s≤1)
    (hsteps : ∀ (R : ℕ → Multiset ℕ), (∀ n, IsShortest S n (R n)) →
      ∀ k A : ℕ, A∈S → 2^k<A → A<2^(k+1) →
      (∀ e≤k, 2^e∈S) →
      (∀ c∈S, c<A → ∃ e≤k, c=2^e) → BudgetedCorridorStep R k A room) :
    S=Set.range (fun k : ℕ => 2^k) := by
  apply classification_of_guarded_corridors hpos hg hgap hu
  intro R hR k A hA hlo hhi hpows hprefix
  apply guarded_corridors_of_budgeted_step R k A room
  · intro h e hh he
    exact hroom h (k-e) hh (by omega)
  · exact hsteps R hR k A hA hlo hhi hpows hprefix

end IndependentCoins489584.RootAssembly

#print axioms IndependentCoins489584.RootAssembly.classification_of_budgeted_steps
