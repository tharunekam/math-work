module
public import CoreCriticality
public import Del06
import all Neg06

public section
namespace E19Critical.Common06
open E19Negative.Common06
open E19Positive.Common06

private theorem distinct : rows.all (fun r => decide r.Nodup) = true := by decide +kernel

/-- The obstruction is six-chromatic, and every single-line deletion admits five colors. -/
theorem six_critical (r : List Nat) (hr : r ∈ rows) :
    (¬ ∃ c : Nat → Fin 5, r.Pairwise fun a b => c a = c b → a &&& b = 0) ∧
    (∃ c : Nat → Fin 6, r.Pairwise fun a b => c a = c b → a &&& b = 0) ∧
    (∀ i < r.length, ∃ c : Nat → Fin 5,
      (r.eraseIdx i).Pairwise fun a b => c a = c b → a &&& b = 0) := by
  have nd : r.Nodup := of_decide_eq_true (List.all_eq_true.mp distinct r hr)
  refine ⟨five_colors_impossible r hr, ?_, ?_⟩
  · cases r with
    | nil => exact ⟨fun _ => 0, .nil⟩
    | cons a rest =>
      have w := proper_after_erasing (a :: rest) hr 0 (by simp)
      exact E19Obstruction.six_colors_of_head_deletion a rest nd w
  · intro i hi
    exact E19Obstruction.coloring_of_witness 0 _ (nd.eraseIdx i) (proper_after_erasing r hr i hi)

#print axioms six_critical
end E19Critical.Common06
