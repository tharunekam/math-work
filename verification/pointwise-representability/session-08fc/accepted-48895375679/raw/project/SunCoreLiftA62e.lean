import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
# Moving actual natural-number axes into bounded CRT coordinates

This small bridge preserves the cardinality and every filtered fiber of a
finite natural-number set contained in an axis range. It also records the
list-count identity needed by the separately owned conditional capacity API.
No full-period enumeration or arithmetic certificate is evaluated here.

The original prime-order peeling argument belongs to session
sess-20261208-1450-91c7b2. This axis/CRT interface is in the existing scope of
sess-20261210-0100-a62e. The conditional Cartesian counting theorem remains
owned by sess-20261210-0037-a639.
-/

namespace SunCoreLiftA62e

/-- Regard the members of a natural-number axis as bounded coordinates. -/
def liftToFin (Q : ℕ) (S : Finset ℕ) : Finset (Fin Q) :=
  Finset.univ.filter (fun x => x.val ∈ S)

/-- A bounded coordinate survives exactly when its natural value survives. -/
@[simp]
theorem mem_liftToFin (Q : ℕ) (S : Finset ℕ) (x : Fin Q) :
    x ∈ liftToFin Q S ↔ x.val ∈ S := by
  simp only [liftToFin, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The natural value map gives a bijection when the original set is bounded. -/
theorem card_liftToFin (Q : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range Q) :
    (liftToFin Q S).card = S.card := by
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    exact (mem_liftToFin Q S x).mp hx
  · intro x _ y _ hxy
    exact Fin.ext hxy
  · intro n hn
    refine ⟨⟨n, Finset.mem_range.mp (hS hn)⟩, ?_, rfl⟩
    exact (mem_liftToFin Q S _).mpr hn

/-- Any natural-number predicate commutes with the coordinate conversion. -/
theorem filter_liftToFin (Q : ℕ) (S : Finset ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (liftToFin Q S).filter (fun x => p x.val) = liftToFin Q (S.filter p) := by
  apply Finset.ext
  intro x
  simp only [Finset.mem_filter, mem_liftToFin]

/-- In particular, the conversion preserves each congruence-fiber count. -/
theorem card_filter_liftToFin (Q : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range Q) (p : ℕ → Prop) [DecidablePred p] :
    ((liftToFin Q S).filter (fun x => p x.val)).card = (S.filter p).card := by
  rw [filter_liftToFin]
  apply card_liftToFin
  intro x hx
  exact hS (Finset.mem_filter.mp hx).1

/-- A natural fiber-capacity bound transfers together with the ambient size bound. -/
theorem card_filter_liftToFin_le_min (Q : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range Q) (p : ℕ → Prop) [DecidablePred p]
    (cap : ℕ) (hcap : (S.filter p).card ≤ cap) :
    ((liftToFin Q S).filter (fun x => p x.val)).card ≤ min S.card cap := by
  rw [card_filter_liftToFin Q S hS p]
  exact le_min (Finset.card_le_card (Finset.filter_subset _ _)) hcap

/-- Returning to natural values recovers exactly the original bounded set. -/
theorem image_val_liftToFin (Q : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range Q) :
    (liftToFin Q S).image Fin.val = S := by
  apply Finset.ext
  intro n
  constructor
  · intro hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact (mem_liftToFin Q S x).mp hx
  · intro hn
    refine Finset.mem_image.mpr ⟨⟨n, Finset.mem_range.mp (hS hn)⟩, ?_, rfl⟩
    exact (mem_liftToFin Q S _).mpr hn

/-- Bounded representatives remain distinct after taking natural values. -/
theorem card_image_val (Q : ℕ) (S : Finset (Fin Q)) :
    (S.image Fin.val).card = S.card := by
  apply Finset.card_image_of_injective
  intro x y hxy
  exact Fin.ext hxy

/-- The list enumeration used by the conditional capacity theorem counts the
same predicate fibers as the finite set, with no duplicate positions. -/
theorem countP_toList_eq_card_filter {α : Type*} [DecidableEq α]
    (S : Finset α) (p : α → Prop) [DecidablePred p] :
    S.toList.countP (fun x => decide (p x)) = (S.filter p).card := by
  simpa only [Finset.toList_toFinset] using
    (List.Nodup.card_eq_countP (P := p) S.nodup_toList).symm

end SunCoreLiftA62e
