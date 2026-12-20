import Mathlib.SetTheory.Cardinal.Ordinal

/-! Recognizing initial ordinals directly from predecessor sets and countable strata. -/

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

universe u

/-- A well-order of size at least κ in which every proper principal segment
has size less than κ has type exactly the initial ordinal of κ. -/
theorem type_eq_initial_of_small_predecessors {X : Type u} (r : X → X → Prop)
    [IsWellOrder X r] (κ : Cardinal.{u}) (size : κ ≤ #X)
    (small : ∀ x : X, #({y : X // r y x}) < κ) : Ordinal.type r = κ.ord := by
  refine le_antisymm (le_of_not_gt ?_) (Cardinal.ord_le.mpr ?_)
  · intro beyond
    let x := Ordinal.enum r ⟨κ.ord, beyond⟩
    have hx : Ordinal.typein r x = κ.ord := Ordinal.typein_enum r beyond
    have bound := small x
    rw [← Ordinal.card_typein x, hx, Cardinal.card_ord] at bound
    exact (lt_irrefl _ bound)
  · simpa only [Ordinal.card_type] using size

/-- A finite initial collection of natural-number strata has size below any
infinite cardinal strictly larger than the size of each single stratum. -/
theorem small_natural_prefixes {X : Type u} (layer : X → ℕ) (κ : Cardinal.{u})
    (inf : ℵ₀ ≤ κ) (rows : ∀ n, #({x : X | layer x = n} : Set X) < κ) :
    ∀ n, #({x : X | layer x < n} : Set X) < κ := by
  intro n
  induction n with
  | zero => simpa using (Cardinal.aleph0_pos.trans_le inf)
  | succ n ih =>
    have sub : {x : X | layer x < n + 1} ⊆ {x : X | layer x < n} ∪ {x : X | layer x = n} := by
      intro x hx
      exact lt_or_eq_of_le (Nat.le_of_lt_succ hx)
    exact (Cardinal.mk_le_mk_of_subset sub).trans_lt ((Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt inf ih (rows n)))

/-- If moving up a well-order never decreases a natural-number stratum, small
strata and a carrier of size at least κ force order type κ.ord. -/
theorem type_eq_initial_of_natural_strata {X : Type u} (r : X → X → Prop)
    [IsWellOrder X r] (κ : Cardinal.{u}) (inf : ℵ₀ ≤ κ) (size : κ ≤ #X)
    (layer : X → ℕ) (ordered : ∀ x y, r x y → layer x ≤ layer y)
    (rows : ∀ n, #({x : X | layer x = n} : Set X) < κ) : Ordinal.type r = κ.ord := by
  apply type_eq_initial_of_small_predecessors r κ size
  intro x
  have sub : {y : X | r y x} ⊆ {y : X | layer y < layer x + 1} :=
    fun y hy => Nat.lt_succ_of_le (ordered y x hy)
  exact (Cardinal.mk_le_mk_of_subset sub).trans_lt
    (small_natural_prefixes layer κ inf rows (layer x + 1))

end OrdinalRay

#print axioms OrdinalRay.type_eq_initial_of_small_predecessors
#print axioms OrdinalRay.small_natural_prefixes
#print axioms OrdinalRay.type_eq_initial_of_natural_strata
