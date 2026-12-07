import Mathlib

namespace Erdos28.ProjectedCut

open Finset

/-- Subtracting the chosen right degrees from the chosen left degrees cancels
all internal edges. The bounds on the two directions of the cut may be chosen
independently at each edge. -/
theorem cut {ι : Type*} (edges : Finset ι) (left right : ι → Bool)
    (y lo hi : ι → ℤ) (hbox : ∀ e ∈ edges, lo e ≤ y e ∧ y e ≤ hi e) :
    (∑ e ∈ edges.filter (fun e => left e=true), y e) -
        (∑ e ∈ edges.filter (fun e => right e=true), y e) ≤
      (∑ e ∈ edges.filter (fun e => left e=true ∧ right e=false), hi e) -
        (∑ e ∈ edges.filter (fun e => left e=false ∧ right e=true), lo e) := by
  classical
  simp only [Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨hl,hu⟩ := hbox e he
  cases h1 : left e <;> cases h2 : right e <;> simp [h1,h2,hl,hu]

end Erdos28.ProjectedCut
