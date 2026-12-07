module
prelude
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import FiniteIndexedViolation
public import RoundedUnitGrid
public import AdditiveUnit45Window

@[expose] public section
namespace Erdos41.UnfoldedCubicDeadline

/-- The multiset predicate in the upstream problem, expanded at order three. -/
abbrev TripleCondition (A : Set Nat) : Prop :=
  ∀ I J : Multiset Nat, (∀i∈I, i∈A) → (∀j∈J, j∈A) →
    I.card = 3 → J.card = 3 → I.sum = J.sum → I = J

theorem indexed_unique {ι : Type} (A : Set Nat) (B : TripleCondition A)
    (v : ι → Nat) (sites : ∀i, v i ∈ A) :
    ListTripleBridge.Unique (fun x => ∃i, v i = x) := by
  intro u w hu hw lu lw se
  have inside (x : Nat) (h : ∃i, v i = x) : x ∈ A := by
    obtain ⟨i, rfl⟩ := h
    exact sites i
  exact Multiset.coe_eq_coe.mp (B (u : Multiset Nat) (w : Multiset Nat)
    (fun x h => inside x (hu x h)) (fun x h => inside x (hw x h)) lu lw se)

theorem labelled_88 (A : Set Nat) (B : TripleCondition A)
    (v : Fin (2^88) → Nat) (inj : Function.Injective v) (sites : ∀i, v i ∈ A) :
    ∃i : Fin (2^88), 2^69 < i.val+1 ∧ (i.val+1)^3 < v i :=
  FiniteIndexedDeadline.locate (2^69) (2^88) (fun i => i^3) RoundedUnitGrid.explicit
    v (fun _ _ e => inj e) (indexed_unique A B v sites)

theorem labelled_45 (A : Set Nat) (B : TripleCondition A)
    (v : Fin (2^45) → Nat) (inj : Function.Injective v) (sites : ∀i, v i ∈ A) :
    ∃i : Fin (2^45), 0 < i.val+1 ∧ (i.val+1+17769884893)^3 < v i :=
  FiniteIndexedDeadline.locate 0 (2^45) (fun i => (i+17769884893)^3)
    AdditiveUnit45Window.shifted v (fun _ _ e => inj e) (indexed_unique A B v sites)

end Erdos41.UnfoldedCubicDeadline
#print axioms Erdos41.UnfoldedCubicDeadline.indexed_unique
#print axioms Erdos41.UnfoldedCubicDeadline.labelled_88
#print axioms Erdos41.UnfoldedCubicDeadline.labelled_45
