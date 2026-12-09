import PositiveSmallComplete

namespace A154258.MaximumCommonPrime.Small

open A154258.SeparatedProgressions

theorem no_seven_through_thirty_million {x d : ℕ} (pos : 0<d) (bound : d≤30000000)
    (allRows : ∀ h : Fin 7, Off (x+h.val*d)) : False := by
  apply Positive.no_seven_through_thirty_million pos bound
  intro h
  obtain ⟨s,t,eligible,eq⟩ := allRows h
  exact ⟨s,t,⟨eligible.1,eligible.2.1⟩,eq⟩

#print axioms no_seven_through_thirty_million

end A154258.MaximumCommonPrime.Small
