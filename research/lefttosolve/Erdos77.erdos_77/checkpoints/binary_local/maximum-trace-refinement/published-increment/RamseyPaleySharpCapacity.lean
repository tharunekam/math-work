import RamseyPaleyCapacityUpper
import RamseyPaleyLinearCapacity

namespace Erdos77PaleyCapacity

open Finset Erdos77PaleyBase Erdos77ProductAlteration

/-- A single subset witnessing the lower bound, along with the uniform
upper bound for every feasible subset in precisely the same domain. -/
theorem exact_linear_order (s : ℕ) (positive : 0 < s) :
    (∃ S ⊆ Fintype.piFinset (fun _ : Fin s => outside.toFinset),
      s*9^s/(64*2^s) ≤ S.card ∧ ∀ I : Fin s → Fin 10, (S ∩ oldBlock I).card ≤ s) ∧
    (∀ S ⊆ Fintype.piFinset (fun _ : Fin s => outside.toFinset),
      (∀ I : Fin s → Fin 10, (S ∩ oldBlock I).card ≤ s) → 2^s*S.card ≤ 9^s*s) :=
  ⟨exists_capped_of_numeric s _ (nine_two_linear_lower s positive),
    fun S sub cap => capped_outsider_words_upper S sub cap⟩

end Erdos77PaleyCapacity

#print axioms Erdos77PaleyCapacity.exact_linear_order
