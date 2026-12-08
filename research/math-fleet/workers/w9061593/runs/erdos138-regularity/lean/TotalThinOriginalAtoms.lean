import OriginalAxisInvariantAtom

namespace OMA.OriginalRectangleMass
open Finset Classical

/-- All small original output classes together cost at most the entire line
budget. Applying the atom theorem to their union avoids a factor depending on
the number of distinct outputs. -/
theorem all_small_original_atoms_cost {I G V : Type*} [Fintype I] [DecidableEq I] [Fintype G]
    (S : Finset (I → G)) (label : (I → G) → V) (t : ℕ)
    (invariant : ∀ i x, x ∈ S → ∀ y ∈ S, (∀ j, j ≠ i → y j=x j) → label y=label x) :
    (S.filter (fun x => (S.filter (fun y => label y=label x)).card < t^(Fintype.card I))).card ≤
      Fintype.card I*(Fintype.card G)^(Fintype.card I-1)*(t-1) := by
  classical
  let small := S.filter (fun x => (S.filter (fun y => label y=label x)).card < t^(Fintype.card I))
  by_contra! surplus
  obtain ⟨a,ha,many⟩ := original_axis_invariant_atom small label t surplus
    (fun i x hx y hy same => invariant i x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 same)
  have sub : small.filter (fun y => label y=label a) ⊆ S.filter (fun y => label y=label a) := by
    intro y hy
    obtain ⟨ys,eq⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp ys).1,eq⟩
  exact (not_lt_of_ge (many.trans (card_le_card sub))) (mem_filter.mp ha).2

/-- Every other actual original point has a whole large original output class. -/
theorem keep_all_large_original_atoms {I G V : Type*} [Fintype I] [DecidableEq I] [Fintype G]
    (S : Finset (I → G)) (label : (I → G) → V) (t : ℕ)
    (invariant : ∀ i x, x ∈ S → ∀ y ∈ S, (∀ j, j ≠ i → y j=x j) → label y=label x) :
    S.card ≤ (S.filter (fun x => t^(Fintype.card I) ≤ (S.filter (fun y => label y=label x)).card)).card +
      Fintype.card I*(Fintype.card G)^(Fintype.card I-1)*(t-1) := by
  classical
  let good (x : I → G) := t^(Fintype.card I) ≤ (S.filter (fun y => label y=label x)).card
  have cut := all_small_original_atoms_cost S label t invariant
  have total := Finset.filter_card_add_filter_neg_card_eq_card good S
  simpa only [good,not_le] using (show S.card ≤ (S.filter good).card +
      Fintype.card I*(Fintype.card G)^(Fintype.card I-1)*(t-1) from by
    rw [← total]
    exact Nat.add_le_add_left (by simpa only [good,not_le] using cut) _)

end OMA.OriginalRectangleMass
