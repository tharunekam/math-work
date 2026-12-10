import Mathlib

/-! Orbit data for the two radius-three trees. Row i occupies bits 6*i through 6*i+5.
Indices 0..8 are the complete matching, 9..43 the single deficit and 44..173 the
unique shortest path. In the last class a matching of size 8, 9 or 10 is allowed. -/

namespace Cage70.Twins

abbrev I := Fin 6
abbrev Mat := I → I → Bool

def degree (f : I → Bool) : ℕ := (Finset.univ.filter fun j => f j = true).card

def mask (v : ℕ) (i j : I) : Bool := v.testBit (6 * i.val + j.val)

def kind (k : Fin 174) : ℕ := if k.val < 9 then 12 else if k.val < 44 then 11 else 10

def Allowed (fixed : Bool) (p : Equiv.Perm I) : Prop :=
  (∀ i j, i.val / 2 = j.val / 2 → (p i).val / 2 = (p j).val / 2) ∧
  (fixed = true → p 0 = 0 ∧ p 1 = 1)

structure Laws (n : ℕ) (M : Mat) : Prop where
  kind : n = 12 ∨ n = 11 ∨ n = 10
  row : ∀ i, degree (M i) ≤ 2
  col : ∀ j, degree (fun i => M i j) ≤ 2
  rs : ∀ i j k, j ≠ k → j.val / 2 = k.val / 2 → M i j = true → M i k = false
  cs : ∀ i k j, i ≠ k → i.val / 2 = k.val / 2 → M i j = true → M k j = false
  full : n ≠ 10 → ∀ i, degree (M i) = (if n = 11 ∧ i = 0 then 1 else 2)
  deficit : n = 11 → degree (fun i => M i 0) ≤ 1
  path : n = 10 → (∀ j, M 0 j = false) ∧ (∀ i, M i 0 = false) ∧ M 1 1 = false ∧
    8 ≤ ∑ i, degree (M i)

def seed (k : Fin 174) : ℕ :=
  ((#[
    0xa14891285, 0x918891285, 0xa12911285, 0x898911285, 0x894a11285, 0xa12a05485,
    0x898a05485, 0x858a06485, 0x85890a485, 0xa14a12181, 0x918a12181, 0xa12a06501,
    0x898a06501, 0x89890a501, 0xa14a12142, 0x918a12142, 0xa12a05502, 0x898a05502,
    0x858a06502, 0xa14889502, 0x918889502, 0x898909502, 0xa14891284, 0x918891284,
    0xa12911284, 0x898911284, 0x912a11284, 0x894a11284, 0xa12a05484, 0x898a05484,
    0xa11a06484, 0x858a06484, 0xa12909484, 0x898909484, 0x85890a484, 0xa12885604,
    0x898885604, 0xa12846604, 0x898846604, 0x891a06604, 0x852a06604, 0x91284a604,
    0x89484a604, 0x85290a604, 0xa12a06500, 0x898a06500, 0x89890a500, 0xa12606100,
    0x898606100, 0xa1250a100, 0x89850a100, 0xa12912100, 0x898912100, 0xa12a12100,
    0xa14a12100, 0x898a12100, 0x918a12100, 0xa06602500, 0x90a602500, 0x606a02500,
    0xa06a02500, 0x50aa02500, 0x90aa02500, 0xa12284500, 0x898284500, 0xa12884500,
    0x898884500, 0xa12206500, 0x80a606500, 0xa12806500, 0x898806500, 0x894888500,
    0x606606000, 0xa06606000, 0x50a606000, 0x90a606000, 0x912606000, 0xa12606000,
    0xa14606000, 0x898606000, 0x918606000, 0xa14a14000, 0x918a14000, 0xa12502100,
    0x898502100, 0x606602100, 0xa06602100, 0x50a602100, 0x90a602100, 0x912602100,
    0xa12602100, 0x894602100, 0xa14602100, 0x898602100, 0x918602100, 0xa12284100,
    0xa12484100, 0x898484100, 0xa12604100, 0x898604100, 0xa12206100, 0xa12406100,
    0x898406100, 0x488606100, 0x888606100, 0x40a606100, 0x80a606100, 0x890606100,
    0xa10606100, 0x812606100, 0x818606100, 0x50a488100, 0x90a488100, 0x912488100,
    0xa12488100, 0x894488100, 0xa14488100, 0x898488100, 0x918488100, 0xa12508100,
    0x50a40a100, 0x90a40a100, 0x91240a100, 0xa1240a100, 0x89440a100, 0xa1440a100,
    0x89840a100, 0x91840a100, 0x89050a100, 0xa1050a100, 0x81250a100, 0x81850a100,
    0x912890100, 0xa12890100, 0x894890100, 0xa14890100, 0x898890100, 0x918890100,
    0xa12180500, 0x898180500, 0x606280500, 0xa06280500, 0x50a280500, 0x90a280500,
    0x912280500, 0xa12280500, 0x894280500, 0x898280500, 0xa12102500, 0x898102500,
    0xa06202500, 0x90a202500, 0x912202500, 0xa12202500, 0x894202500, 0x898202500,
    0xa02502500, 0x888502500, 0x902602500, 0xa02602500, 0x884602500, 0x806602500,
    0x888602500, 0x80a602500, 0xa02a02500, 0x484a02500, 0x806a02500, 0x890284500,
    0x812284500, 0x888484500, 0x80a484500, 0x40a884500, 0x812206500, 0x488806500 ] : Array ℕ)[k.val]!)

end Cage70.Twins

#print axioms Cage70.Twins.seed
