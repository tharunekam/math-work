import PositiveCases

namespace CageWitness.Packed

abbrev b := CageWitness.Examples.b
abbrev c := CageWitness.Examples.c

structure Entry where
  bits : Nat
  t : Fin 3
  flip : Bool
  p : Nat
  invP : Nat
  l : Nat
  invL : Nat

/-- Oceanswave labels index the 35 point rows and 35 line columns. -/
def relation (bits : Nat) (x y : Fin 35) : Bool := bits.testBit (35*x.val + y.val)

/-- Unused six-bit values above 34 are reduced into the finite index type.
The source certificate stores only values from zero through 34. -/
def image (code : Nat) (x : Fin 35) : Fin 35 :=
  ⟨((code >>> (6*x.val)) % 64) % 35, Nat.mod_lt _ (by decide)⟩

def valid (e : Entry) : Bool :=
  decide (CageWitness.Checks b c (relation e.bits) e.t e.flip
    (image e.p) (image e.invP) (image e.l) (image e.invL))

def Supports (R : Fin 35 → Fin 35 → Bool) : Prop :=
  ∃ t : Fin 3, ∃ flip : Bool, ∃ p l : Equiv.Perm (Fin 35), ∀ x y,
    y = x ∨ y = (b t).get x ∨ y = (c t).get x →
      (if flip then R (p y) (l x) else R (p x) (l y)) = true

theorem check_sound (e : Entry) (ok : valid e = true) : Supports (relation e.bits) :=
  CageWitness.sound b c (relation e.bits) e.t e.flip
    (image e.p) (image e.invP) (image e.l) (image e.invL) (of_decide_eq_true ok)

theorem supports_of_mem (xs : List Entry) (ok : xs.all valid = true)
    (e : Entry) (he : e ∈ xs) : Supports (relation e.bits) :=
  check_sound e ((List.all_eq_true.mp ok) e he)

end CageWitness.Packed
#print axioms CageWitness.Packed.supports_of_mem
