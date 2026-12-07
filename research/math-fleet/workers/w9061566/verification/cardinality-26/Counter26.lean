import CounterAdapter
import PrefixClosed

/-! The ordinary Finset consequence of the closed prefix computation. -/

namespace Erdos28.PrefixCounter

/-- Any finite set of natural numbers representing 0 through 328 has at least 27 members. -/
theorem cover_requires_27 (T : Finset ℕ)
    (cov : ∀ n ≤ 328, ∃ a ∈ T, ∃ b ∈ T, a+b=n) : 27 ≤ T.card := by
  by_contra! small
  obtain ⟨S,sub,size⟩ := Infinite.exists_superset_card_eq T 26 (by omega)
  apply no_cover_26_of_closed PrefixCutoff.cutoff26_closed S size
  intro n hn
  obtain ⟨a,ha,b,hb,h⟩ := cov n hn
  exact ⟨a,sub ha,b,sub hb,h⟩

end Erdos28.PrefixCounter

#print axioms Erdos28.PrefixCounter.cover_requires_27
