import Common

namespace W40RowCache
open W40Joint W40PackedBoard

def materialize (base length : Nat) : Array (List Lit) :=
  Array.ofFn fun k : Fin length => read (base+k.val)

structure Block where
  base : Nat
  length : Nat
  data : Array (List Lit)
  certified : materialize base length = data

def makeBlock (base length : Nat) (known : {a : Array (List Lit) // materialize base length = a}) : Block :=
  ⟨base,length,known.val,known.property⟩

def lookup (b : Block) (j : Nat) : List Lit :=
  if b.base ≤ j then (b.data[j-b.base]?).getD (read j) else read j

theorem lookup_eq (b : Block) (j : Nat) : lookup b j = read j := by
  unfold lookup
  split
  next lo =>
    rw [← b.certified]
    unfold materialize
    rw [Array.getElem?_ofFn]
    split
    · simp [Nat.add_sub_of_le lo]
    · rfl
  next => rfl

end W40RowCache
#print axioms W40RowCache.lookup_eq
