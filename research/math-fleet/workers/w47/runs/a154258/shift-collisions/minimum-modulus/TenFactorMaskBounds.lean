import TenFactorDataDefinitions

namespace A154258.TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

def maskBlockChecked (first count : Nat) : Bool :=
  (List.range count).all (fun offset =>
    decide (∀ index ∈ masks (first + offset), index < 255))

theorem mask_subset_of_checked_block (first count choice : Nat)
    (checked : maskBlockChecked first count = true)
    (lower : first ≤ choice) (upper : choice < first + count) :
    masks choice ⊆ Finset.range 255 := by
  unfold maskBlockChecked at checked
  have offset : choice - first < count := by omega
  have tested := (List.all_eq_true.mp checked) (choice - first) (List.mem_range.mpr offset)
  have bound : ∀ index ∈ masks choice, index < 255 := by
    have exact_index : first + (choice - first) = choice := by omega
    simpa only [exact_index] using of_decide_eq_true tested
  intro index member
  exact Finset.mem_range.mpr (bound index member)

#print axioms mask_subset_of_checked_block

end A154258.TenFactorCertificate
