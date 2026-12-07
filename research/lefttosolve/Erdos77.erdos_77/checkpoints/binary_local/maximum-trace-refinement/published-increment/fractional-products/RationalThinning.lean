import CliqueDeletion
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

namespace Erdos77RationalThinning

open Finset

/-- Integer coin with q equally likely outcomes and exactly w successes. -/
def prefix (q w : ℕ) : Finset (Fin q) := univ.filter (fun i => i.val < w)

theorem card_prefix {q w : ℕ} (hw : w ≤ q) : (prefix q w).card = w := by
  calc
    _ = (range w).card := by
      apply card_bij (fun i _ => i.val)
      · intro i hi
        exact mem_range.mpr (mem_filter.mp hi).2
      · intro i _ j _ eq
        exact Fin.ext eq
      · intro i hi
        have iw := mem_range.mp hi
        exact ⟨⟨i,iw.trans_le hw⟩, mem_filter.mpr ⟨mem_univ _, iw⟩, rfl⟩
    _ = _ := card_range _

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Sample each vertex v with its own integer numerator over the common denominator q. -/
def selected {q : ℕ} (w : α → ℕ) (x : α → Fin q) : Finset α :=
  univ.filter (fun v => (x v).val < w v)

/-- The exact finite number of assignments in which every member of E survives.
All counts use natural numbers and the actual function space. -/
theorem assignments_containing {q : ℕ} (w : α → ℕ) (valid : ∀ v, w v ≤ q) (E : Finset α) :
    (univ.filter (fun x : α → Fin q => E ⊆ selected w x)).card =
      (∏ v ∈ E, w v)*q^(Fintype.card α-E.card) := by
  classical
  let choices (v : α) := if v ∈ E then prefix q (w v) else univ
  have same : (univ.filter (fun x : α → Fin q => E ⊆ selected w x)) = Fintype.piFinset choices := by
    ext x
    constructor
    · intro hx
      apply Fintype.mem_piFinset.mpr
      intro v
      by_cases he : v ∈ E
      · rw [show choices v = prefix q (w v) from if_pos he]
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ((mem_filter.mp hx).2 he)).2⟩
      · rw [show choices v = univ from if_neg he]
        exact mem_univ _
    · intro hx
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      intro v he
      have hv := Fintype.mem_piFinset.mp hx v
      rw [show choices v = prefix q (w v) from if_pos he] at hv
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
  have factors (v : α) : (choices v).card = if v ∈ E then w v else q := by
    by_cases he : v ∈ E
    · simpa only [choices, if_pos he] using card_prefix (valid v)
    · simp [choices,he]
  have yes : (univ.filter (fun v : α => v ∈ E)) = E := by ext; simp
  have no : (univ.filter (fun v : α => v ∉ E)) = univ \ E := by ext; simp
  rw [same, Fintype.card_piFinset]
  simp_rw [factors]
  rw [prod_ite, yes, no, prod_const, card_sdiff_of_subset (subset_univ E), card_univ]

end Erdos77RationalThinning

#print axioms Erdos77RationalThinning.card_prefix
#print axioms Erdos77RationalThinning.assignments_containing
