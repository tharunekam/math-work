import SmallCardinalUnions
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- If lists of size at most κ cover every pair in one direction, the whole
set has size at most κ⁺.  No regularity assumption on κ is needed. -/
theorem small_pair_lists_cardinal_bound {I : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (S : I → Set I) (small : ∀ i, #(S i) ≤ κ)
    (covers : ∀ i j, i ≠ j → j ∈ S i ∨ i ∈ S j) : #I ≤ Order.succ κ := by
  classical
  by_contra! large
  let K := (Order.succ κ).ord.ToType
  have size : #K = Order.succ κ := by simp [K]
  have gap : κ < Order.succ κ := Order.lt_succ κ
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (size.le.trans large.le)
  let U : Set I := Set.range e ∪ ⋃ k : K, S (e k)
  have urange : #(Set.range e) = Order.succ κ := (Cardinal.mk_range_eq _ e.injective).trans size
  have usize : #U ≤ Order.succ κ := (Cardinal.mk_union_le _ _).trans (calc
    #(Set.range e) + #(⋃ k : K, S (e k)) ≤ Order.succ κ + Order.succ κ :=
      add_le_add urange.le (mk_iUnion_le_infinite_cardinal (infinite.trans gap.le)
        size.le _ (fun k => (small (e k)).trans gap.le))
    _ = _ := Cardinal.add_eq_self (infinite.trans gap.le))
  obtain ⟨x,hx⟩ : ∃ x : I, x ∉ U := by
    by_contra! full
    have eq : U = Set.univ := Set.eq_univ_of_forall full
    rw [eq, Cardinal.mk_univ] at usize
    exact large.not_ge usize
  have incl : Set.range e ⊆ S x := by
    rintro _ ⟨k,rfl⟩
    have ne : e k ≠ x := fun eq => hx (Or.inl ⟨k,eq⟩)
    exact (covers (e k) x ne).resolve_left (fun h => hx (Or.inr (Set.mem_iUnion.mpr ⟨k,h⟩)))
  exact gap.not_ge (urange.symm.le.trans ((Cardinal.mk_le_mk_of_subset incl).trans (small x)))

end OrdinalRay

#print axioms OrdinalRay.small_pair_lists_cardinal_bound
