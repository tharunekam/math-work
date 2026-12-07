module
prelude
public import SortedTripleMask
public import ComplementaryGapSplit

@[expose] public section
namespace Erdos41.NineSchurWitnesses

def pattern : List Nat := [1,10,11,100,1000,1100,101,1010,1111]

def examples : List (Nat × List Nat) := [
  (1,[1,12,102,112,1112]), (10,[1,12,1011,1012,1112]),
  (11,[1,11,1011,1111,1112]), (100,[1,102,1101,1102,1112]),
  (1000,[1,1011,1101,1111,1112]), (1100,[1,1001,1011,1012,1112]),
  (101,[1,101,1101,1111,1112]), (1010,[1,1001,1101,1102,1112]),
  (1111,[1,1000,1001,1011,1101])]

private def passed (r : List Nat) : Bool :=
  (SortedTripleMask.run 0 ((SortedTripleMask.triples r).map List.sum)).isSome

private def hasGap (r : List Nat) (d : Nat) : Bool :=
  r.any (fun x => r.contains (x+d))

private theorem gap_spec (r : List Nat) (d : Nat) :
    hasGap r d = true ↔ ComplementaryGapSplit.Gap (fun x => x∈r) d := by
  simp only [hasGap, List.any_eq_true, List.contains_iff_mem, ComplementaryGapSplit.Gap]

set_option maxRecDepth 16384 in
private theorem verified : examples.all (fun e =>
    passed e.2 && pattern.all (fun d => hasGap e.2 d == (d != e.1))) = true := by
  decide +kernel

/-- Every one of the nine holes has a B₃ witness which realizes precisely
the other eight lengths among these tests. -/
theorem all_holes {d : Nat} (hd : d∈pattern) :
    ∃ r : List Nat, ListTripleBridge.Unique (fun x => x∈r) ∧
      ∀ z∈pattern, (ComplementaryGapSplit.Gap (fun x => x∈r) z ↔ z≠d) := by
  have covers : examples.map Prod.fst = pattern := rfl
  have hm : d∈examples.map Prod.fst := covers.symm ▸ hd
  obtain ⟨⟨_,r⟩,hr,rfl⟩ := List.mem_map.mp hm
  have test := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified _ hr)
  refine ⟨r,SortedTripleMask.b3_of_pass r test.1,?_⟩
  intro z hz
  have eqv := List.all_eq_true.mp test.2 z hz
  rw [←gap_spec]
  simp only [beq_iff_eq] at eqv
  simp [eqv]

end Erdos41.NineSchurWitnesses

#print axioms Erdos41.NineSchurWitnesses.all_holes
