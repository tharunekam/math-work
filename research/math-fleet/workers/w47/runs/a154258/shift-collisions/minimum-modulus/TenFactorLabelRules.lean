import TenFactorData
import FiniteResidueCovers

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

/-- Every negative label records its unique concrete profile index. -/
theorem negative_label_formula :
    ∀ choice : Fin 5148, labels choice.val < 0 →
      3742 ≤ choice.val ∧ labels choice.val = 3741 - (choice.val : Int) := by
  decide +kernel

theorem negative_label_unique (first : Nat) (first_allowed : first ∈ Finset.range 5148)
    (second : Nat) (second_allowed : second ∈ Finset.range 5148)
    (negative : labels first < 0) (equal : labels first = labels second) :
    first = second := by
  have first_formula := negative_label_formula
    ⟨first, Finset.mem_range.mp first_allowed⟩ negative
  have second_negative : labels second < 0 := by omega
  have second_formula := negative_label_formula
    ⟨second, Finset.mem_range.mp second_allowed⟩ second_negative
  omega

#print axioms negative_label_formula
#print axioms negative_label_unique

end A154258.TenFactorCertificate
