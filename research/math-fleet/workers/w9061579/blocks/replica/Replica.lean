prelude
import Init.Prelude

namespace A087597.Replica

noncomputable def gap (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

noncomputable def residue (d x : Nat) : Nat :=
  let u := Nat.mod x 10
  let v := Nat.mod (Nat.div x 10) 10
  let w := Nat.mod (Nat.div x 100) 10
  Nat.mod (Nat.add (gap d u) (Nat.add (Nat.mul 10 (gap u v)) (Nat.mul 100 (gap v w)))) 125

noncomputable def image (d a j : Nat) : Nat := residue d (Nat.add a (Nat.mul 125 j))

noncomputable def multiplicity (d a b : Nat) : Nat :=
  Nat.rec 0 (fun j acc => Nat.add acc (Bool.rec 0 1 (Nat.beq (image d a j) b))) 8

noncomputable def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec true (fun j acc => Bool.and acc (p j)) n

noncomputable def row (d a : Nat) : Bool :=
  allBelow 8 (fun j => Nat.ble (multiplicity d a (image d a j)) 5)

noncomputable def digit (d : Nat) : Bool := allBelow 125 (row d)

theorem exact_first : Eq (multiplicity 0 25 25) 5 := Eq.refl 5
theorem exact_second : Eq (multiplicity 9 99 25) 5 := Eq.refl 5

#print axioms exact_first
#print axioms exact_second
end A087597.Replica
