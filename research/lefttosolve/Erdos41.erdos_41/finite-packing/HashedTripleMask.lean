module
prelude
public import SortedTripleMask

@[expose] public section
namespace Erdos41.HashedTripleMask

private theorem pullback (f : Nat → Nat) (l : List Nat) (hd : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    exact ⟨fun ha => fresh (List.mem_map.mpr ⟨a,ha,rfl⟩), ih rest⟩

theorem b3_of_coded_run (row : List Nat) (code : Nat → Nat) {final : Nat}
    (h : SortedTripleMask.run 0 ((SortedTripleMask.triples row).map (fun t => code t.sum))=some final) :
    PrefixTransplant.B3 (fun x => x∈row) := by
  apply SortedTripleMask.b3_of_nodup row
  apply pullback code
  simpa only [List.map_map, Function.comp_def] using SortedTripleMask.nodup_of_run h

theorem coded_step (f : Nat → List (List Nat)) (encode : List Nat → Nat)
    {a s t u : Nat} {xs : List Nat}
    (first : SortedTripleMask.run s ((f a).map encode)=some t)
    (rest : SortedTripleMask.run t ((xs.flatMap f).map encode)=some u) :
    SortedTripleMask.run s (((a::xs).flatMap f).map encode)=some u := by
  rw [List.flatMap_cons,List.map_append,SortedTripleMask.run_append,first]
  exact rest

end Erdos41.HashedTripleMask
#print axioms Erdos41.HashedTripleMask.b3_of_coded_run
