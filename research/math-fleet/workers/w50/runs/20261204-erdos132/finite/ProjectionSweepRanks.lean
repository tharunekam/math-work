import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.ProjectionSweepRanks

open Finset

/-- Every nondecreasing ordering of the same labelled points has the same
values at each rank, even if a whole projection level is tied. -/
private theorem ranked_le {n : ℕ} {α β : Type*} [LinearOrder β]
    (key : α → β) (f g : Fin n ≃ α)
    (left : Monotone (fun j => key (f j))) (right : Monotone (fun j => key (g j)))
    (i : Fin n) : key (f i)≤key (g i) := by
  classical
  by_contra! strict
  let send := fun j => f.symm (g j)
  have injective : Function.Injective send := f.symm.injective.comp g.injective
  have maps : (Iic i).image send ⊆ Iio i := by
    intro h hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    apply mem_Iio.mpr
    by_contra! backward
    have earlier : key (g j)≤key (g i) := right (mem_Iic.mp hj)
    have later : key (f i)≤key (g j) := by
      simpa [send] using left backward
    exact (not_lt_of_ge (later.trans earlier)) strict
  have bound := card_le_card maps
  rw [card_image_of_injective _ injective,Fin.card_Iic,Fin.card_Iio] at bound
  omega

theorem equal_ranked_keys {n : ℕ} {α β : Type*} [LinearOrder β]
    (key : α → β) (f g : Fin n ≃ α)
    (left : Monotone (fun j => key (f j))) (right : Monotone (fun j => key (g j)))
    (i : Fin n) : key (f i)=key (g i) :=
  le_antisymm (ranked_le key f g left right i) (ranked_le key g f right left i)

/-- At a rank with both immediate neighbors, a change of the labelled point
at an event forces that point to tie with one of its neighbors in the old
ordering. Apply this to the projection sweep with key equal to event height. -/
theorem moved_ties_neighbor {n : ℕ} {α β : Type*} [LinearOrder β]
    (key : α → β) (f g : Fin n ≃ α)
    (left : Monotone (fun j => key (f j))) (right : Monotone (fun j => key (g j)))
    (l i r : Fin n) (prev : l.val+1=i.val) (next : i.val+1=r.val)
    (moved : f i≠g i) : key (f l)=key (f i) ∨ key (f i)=key (f r) := by
  let j := f.symm (g i)
  have hit : f j=g i := f.apply_symm_apply _
  have same : key (f j)=key (f i) := (congrArg key hit).trans (equal_ranked_keys key f g left right i).symm
  have unequal : j≠i := by
    intro eq
    exact moved (eq ▸ hit)
  have inward : l ≤ i := by omega
  have outward : i ≤ r := by omega
  rcases lt_or_gt_of_ne unequal with low|high
  · left
    have before : j ≤ l := by omega
    exact le_antisymm (left inward) (same ▸ left before)
  · right
    have after : r ≤ j := by omega
    exact le_antisymm (left outward) (same ▸ left after)

end Erdos132.ProjectionSweepRanks

#print axioms Erdos132.ProjectionSweepRanks.equal_ranked_keys
#print axioms Erdos132.ProjectionSweepRanks.moved_ties_neighbor
