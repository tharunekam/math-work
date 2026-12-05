import FleetHelpers.WordRelabel

namespace FleetHelpers.WordRelabel
open FleetHelpers.CoreDegreeFrontier

/-- Relabel a full hypergraph on `n+1` vertices using a little-endian nibble word. -/
def familyCheck (n source target word : Nat) : Bool :=
  cached n word (active (triples (n+1)) source)
    (signature (active (triples (n+1)) target))

theorem family_reflects (n source target word : Nat)
    (ok : familyCheck n source target word = true) :
    (permutation (n+1) word).Perm (List.range (n+1)) ∧
    ∀ edge : Nat → Prop,
      (∃ t ∈ active (triples (n+1)) source, ∀ i, edge i ↔ ∃ j ∈ t, digit word j = i) ↔
      Realizes (active (triples (n+1)) target) edge := by
  obtain ⟨perm,eq⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true perm,?_⟩
  intro edge
  apply Iff.trans _ (signature_ext (of_decide_eq_true eq) edge)
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨t.map (digit word),List.mem_map.mpr ⟨t,ht,rfl⟩,
      fun i => (h i).trans List.mem_map.symm⟩
  · rintro ⟨f,hf,h⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
    exact ⟨t,ht,fun i => (h i).trans List.mem_map⟩

end FleetHelpers.WordRelabel
