import PhysicalGraphBits

namespace Erdos132.PhysicalGraphSeeds
open Erdos132.PhysicalMinorCertificate Erdos132.PhysicalGraphBits

def nSites (matching : Bool) := if matching then 6 else 5
def nBits (matching : Bool) := if matching then 12 else 7
def optional (matching : Bool) : Array (Nat × Nat) := if matching then
  #[(0,2),(1,2),(0,3),(1,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5)] else #[(0,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4)]
def forced (matching : Bool) (i j : Nat) : Bool :=
  if matching then ([(0,1),(2,3),(4,5)] : List (Nat × Nat)).contains (min i j,max i j)
  else ([(0,1),(1,2),(3,4)] : List (Nat × Nat)).contains (min i j,max i j)
def position (m : Bool) (i j : Nat) := (optional m).toList.idxOf (min i j,max i j)
def expected (m : Bool) (k i j : Nat) : Bool :=
  if i=j then false else if forced m i j then true else k.testBit (position m i j)

def compare (m : Bool) (k : Nat) : Bool :=
  let g := seed m k
  g.size==nSites m && (indices (nSites m)).all (fun i =>
    (indices (nSites m)).all (fun j => adjacent g i j==expected m k i j))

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


theorem pointwise {m : Bool} {k : Nat} (ok : compare m k=true) :
    (seed m k).size=nSites m ∧ ∀i<nSites m,∀j<nSites m,adjacent (seed m k) i j=expected m k i j := by
  have and := Bool.and_eq_true_iff.mp ok
  refine ⟨eq_of_beq and.1,?_⟩
  intro i hi j hj
  have row := List.all_eq_true.mp and.2 i (List.mem_range.mpr hi)
  exact eq_of_beq (List.all_eq_true.mp row j (List.mem_range.mpr hj))
end Erdos132.PhysicalGraphSeeds
#print axioms Erdos132.PhysicalGraphSeeds.optional_correct
#print axioms Erdos132.PhysicalGraphSeeds.pointwise
