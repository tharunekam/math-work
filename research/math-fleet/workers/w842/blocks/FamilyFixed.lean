import FamilyClassification

namespace EricksonFamily

open EricksonXorArithmetic

/-- Any attainable full count above three has a layout within the anchor budget. -/
theorem fixed_shift {c m h : Nat} (positive : 4≤c-h) (available : c-h∉bad)
    (excluded : m-h∈bad) :
    ∃ n : Nat, 0<n ∧ n≤2*c ∧ Spec n (c-h) ∧ ∀ q : Nat, ¬Spec q (m-h) := by
  obtain ⟨n,full⟩ := (spec_classification (c-h)).mpr available
  have cap := spec_order full positive
  refine ⟨n,cap.1,by omega,full,?_⟩
  intro q witness
  exact (spec_classification (m-h)).mp ⟨q,witness⟩ excluded

end EricksonFamily
