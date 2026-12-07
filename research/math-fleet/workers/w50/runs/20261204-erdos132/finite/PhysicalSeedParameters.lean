import Init

namespace Erdos132.PhysicalSeedParameters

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

/-- Encode one entire adjacency row, with the bit for vertex zero least significant. -/
def pack : Nat → (Nat→Bool) → Nat
  | 0,_ => 0
  | n+1,f => (if f n then 2^n else 0)+pack n f

theorem pack_lt (n : Nat) (f : Nat→Bool) : pack n f<2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    cases hf : f n <;> simp [pack,hf,Nat.pow_succ] <;> omega

theorem pack_bit {n i : Nat} (f : Nat→Bool) (hi : i<n) :
    (pack n f).testBit i=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i=n
    · subst i
      have empty := Nat.testBit_lt_two_pow (pack_lt n f)
      cases hf : f n <;> simp [pack,hf,Nat.testBit_two_pow_add_eq,empty]
    · have small : i<n := by omega
      cases hf : f n <;> simp [pack,hf,Nat.testBit_two_pow_add_gt small,ih small]

/-- The rows of the labelled seed graph use the same bit ordering as the minor certificates. -/
def seed (m : Bool) (k : Nat) : Array Nat :=
  ((List.range (nSites m)).map (fun i => pack (nSites m) (expected m k i))).toArray

@[simp] theorem size_seed (m : Bool) (k : Nat) : (seed m k).size=nSites m := by
  simp [seed]

theorem seed_bit (m : Bool) (k i j : Nat) (hi : i<nSites m) (hj : j<nSites m) :
    (seed m k)[i]!.testBit j=expected m k i j := by
  have bound : i<(seed m k).size := by simpa using hi
  rw [getElem!_pos (seed m k) i bound]
  simpa [seed] using pack_bit (expected m k i) hj

end Erdos132.PhysicalSeedParameters
#print axioms Erdos132.PhysicalSeedParameters.seed_bit
