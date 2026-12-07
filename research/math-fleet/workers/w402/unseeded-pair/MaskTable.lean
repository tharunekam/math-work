import Init

namespace W402.MaskTable

/-- Obtain the index of a singleton bit using a 32-entry perfect hash. -/
def singletonIndex (singleton : Nat) : Nat :=
  let key := ((singleton * 0x077cb531) >>> 27) % 32
  (0x4a8ab3499a3c275bb77f412397d2de1e1dd17020 >>> (5 * key)) % 32

def indexOfLowest (mask : Nat) : Nat :=
  singletonIndex (mask ^^^ (mask &&& (mask-1)))

def nibbleWeight (n : Nat) : Nat :=
  (0x8da691691448 >>> (3 * (n % 16))) % 8

def directNibbleWeight (n : Nat) : Nat :=
  n % 2 + (n >>> 1) % 2 + (n >>> 2) % 2 + (n >>> 3) % 2

private theorem singleton_table : ∀ i : Fin 32, singletonIndex (2^i.val) = i.val := by
  decide +kernel

private theorem nibble_table : ∀ i : Fin 16, nibbleWeight i.val = directNibbleWeight i.val := by
  decide +kernel

theorem singletonIndex_pow {i : Nat} (small : i < 32) : singletonIndex (2^i) = i :=
  singleton_table ⟨i, small⟩

theorem nibbleWeight_valid (n : Nat) : nibbleWeight n = directNibbleWeight (n % 16) := by
  have checked := nibble_table ⟨n % 16, Nat.mod_lt n (by decide)⟩
  change nibbleWeight (n % 16) = _ at checked
  simpa only [nibbleWeight, Nat.mod_mod] using checked

theorem lowest_of_split {mask remainder i : Nat} (small : i < 32)
    (old : mask &&& (mask-1) = remainder) (singleton : mask ^^^ remainder = 2^i) :
    indexOfLowest mask = i := by
  unfold indexOfLowest
  rw [old, singleton, singletonIndex_pow small]

end W402.MaskTable
#print axioms W402.MaskTable.singletonIndex_pow
#print axioms W402.MaskTable.nibbleWeight_valid
#print axioms W402.MaskTable.lowest_of_split
