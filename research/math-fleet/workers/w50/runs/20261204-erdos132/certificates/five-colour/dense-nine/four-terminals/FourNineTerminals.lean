module
prelude
public import Init.Data.Nat.Div.Basic
public section

namespace Erdos132.FourNineTerminals

@[expose] def power5 : Nat → Nat
  | 0 => 1
  | Nat.succ j => Nat.mul 5 (power5 j)

/-- Upper triangular edge words use base five, earliest pair first. -/
@[expose] def colour (w i : Nat) : Nat := Nat.mod (Nat.div w (power5 i)) 5

structure ThreeIntersections (w : Nat) : Prop where
  e05 : Eq (colour w 4) 2
  e07 : Eq (colour w 6) 2
  e08 : Eq (colour w 7) 2
  e15 : Eq (colour w 11) 1
  e17 : Eq (colour w 13) 1
  e18 : Eq (colour w 14) 1

/-- Upper triangular colour word `300121220021211312211211223000000444`. -/
@[expose] def word0 : Nat := 14435505107526649726754503
theorem term0 : ThreeIntersections word0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Upper triangular colour word `300121220021211312211211223000000334`. -/
@[expose] def word1 : Nat := 13737013176565040840035753
theorem term1 : ThreeIntersections word1 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Upper triangular colour word `300121220021211312211211223040040040`. -/
@[expose] def word2 : Nat := 2347087100629677070504503
theorem term2 : ThreeIntersections word2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Upper triangular colour word `300121220021211312211211223000000443`. -/
@[expose] def word3 : Nat := 11525122061853279365426378
theorem term3 : ThreeIntersections word3 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end Erdos132.FourNineTerminals
#print axioms Erdos132.FourNineTerminals.term0
#print axioms Erdos132.FourNineTerminals.term1
#print axioms Erdos132.FourNineTerminals.term2
#print axioms Erdos132.FourNineTerminals.term3
