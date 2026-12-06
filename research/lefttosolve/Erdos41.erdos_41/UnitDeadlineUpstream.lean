module

public import DecidablePrefixes
public import StructuralUpstream
public import FiniteIndexedDeadline
public import FiniteUnitCubicHorizon

@[expose] public section
namespace Erdos41.PrefixSearch

/-- The cubic obstruction criterion at coefficient one holds at this
explicit depth for the original multiset triple condition. -/
theorem no_unit_prefix : ¬ Nonempty (Prefix (fun i => (i+1)^3) (65^8192)) := by
  rintro ⟨p⟩
  let vals (i : Fin (65^8192)) := (p.val i).val
  have uniq : ListTripleBridge.Unique (fun x => ∃i,vals i=x) :=
    (list_B3_iff_upstream (fun x => ∃i,vals i=x)).mpr p.property.2
  exact FiniteIndexedDeadline.excludes (64^8192) (65^8192) (fun i => i^3)
    FiniteUnitCubicHorizon.explicit vals (fun _ _ h => p.property.1.injective h) uniq
    (fun i => Nat.le_of_lt_succ (p.val i).isLt)

/-- The actual finite Boolean appearing in the equivalent formulation of
Erdős 41 evaluates to false at coefficient one and depth 65^8192. -/
theorem unit_deadline_false : prefixExists (fun i => (i+1)^3) (65^8192)=false := by
  cases eq : prefixExists (fun i => (i+1)^3) (65^8192) with
  | false => rfl
  | true => exact (no_unit_prefix ((prefixExists_spec _ _).mp eq)).elim

end Erdos41.PrefixSearch
#print axioms Erdos41.PrefixSearch.no_unit_prefix
#print axioms Erdos41.PrefixSearch.unit_deadline_false
