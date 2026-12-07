module

public import DecidablePrefixes
public import StructuralUpstream
public import FiniteIndexedDeadline
public import RoundedUnitGrid

@[expose] public section
namespace Erdos41.PrefixSearch

/-- A one-based rank obstruction gives a negative answer for the upstream
zero-based finite-prefix predicate at the same depth. -/
theorem false_of_window (lo top : Nat) (bound : Nat → Nat)
    (violation : ∀a : Nat → Nat,
      (∀i j,lo<i → i≤top → lo<j → j≤top → a i=a j → i=j) →
      ListTripleBridge.Unique (fun x => ∃i,lo<i ∧ i≤top ∧ a i=x) →
      ∃i,lo<i ∧ i≤top ∧ bound i<a i) :
    ¬ Nonempty (Prefix (fun i => bound (i+1)) top) := by
  rintro ⟨p⟩
  let vals (i : Fin top) := (p.val i).val
  have uniq : ListTripleBridge.Unique (fun x => ∃i,vals i=x) :=
    (list_B3_iff_upstream (fun x => ∃i,vals i=x)).mpr p.property.2
  exact FiniteIndexedDeadline.excludes lo top bound violation vals
    (fun _ _ h => p.property.1.injective h) uniq
    (fun i => Nat.le_of_lt_succ (p.val i).isLt)

theorem no_unit_prefix_88 : ¬ Nonempty (Prefix (fun i => (i+1)^3) (2^88)) :=
  false_of_window (2^69) (2^88) (fun i => i^3) RoundedUnitGrid.explicit

theorem unit_deadline_false_88 : prefixExists (fun i => (i+1)^3) (2^88)=false := by
  cases eq : prefixExists (fun i => (i+1)^3) (2^88) with
  | false => rfl
  | true => exact (no_unit_prefix_88 ((prefixExists_spec _ _).mp eq)).elim

end Erdos41.PrefixSearch
#print axioms Erdos41.PrefixSearch.false_of_window
#print axioms Erdos41.PrefixSearch.no_unit_prefix_88
#print axioms Erdos41.PrefixSearch.unit_deadline_false_88
