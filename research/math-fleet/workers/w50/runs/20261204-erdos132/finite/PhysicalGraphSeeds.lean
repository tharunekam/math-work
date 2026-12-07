import PhysicalGraphBits

namespace Erdos132.PhysicalGraphSeeds
open Erdos132.PhysicalMinorCertificate Erdos132.PhysicalGraphBits

abbrev nSites := Erdos132.PhysicalSeedParameters.nSites
abbrev nBits := Erdos132.PhysicalSeedParameters.nBits
abbrev optional := Erdos132.PhysicalSeedParameters.optional
abbrev forced := Erdos132.PhysicalSeedParameters.forced
abbrev position := Erdos132.PhysicalSeedParameters.position
abbrev expected := Erdos132.PhysicalSeedParameters.expected

def optional_table (m : Bool) : Bool :=
  (indices (nSites m)).all (fun i => (indices (nSites m)).all (fun j =>
    i==j || forced m i j || (decide (position m i j<nBits m) &&
      (optional m)[position m i j]! == (min i j,max i j))))

theorem optional_correct (m : Bool) (i j : Nat) (hi : i<nSites m) (hj : j<nSites m)
    (ne : i≠j) (h : forced m i j=false) :
    position m i j<nBits m ∧ (optional m)[position m i j]! = (min i j,max i j) := by
  have table : optional_table m=true := by cases m <;> decide +kernel
  have row := List.all_eq_true.mp table i (List.mem_range.mpr hi)
  have cell := List.all_eq_true.mp row j (List.mem_range.mpr hj)
  simpa [ne,h] using cell


theorem exact_seed (m : Bool) (k : Nat) (_hk : k<2^(nBits m)) :
    (seed m k).size=nSites m ∧ ∀i<nSites m,∀j<nSites m,adjacent (seed m k) i j=expected m k i j :=
  ⟨Erdos132.PhysicalSeedParameters.size_seed m k,fun i hi j hj =>
    Erdos132.PhysicalSeedParameters.seed_bit m k i j hi hj⟩

end Erdos132.PhysicalGraphSeeds
#print axioms Erdos132.PhysicalGraphSeeds.optional_correct
#print axioms Erdos132.PhysicalGraphSeeds.exact_seed
