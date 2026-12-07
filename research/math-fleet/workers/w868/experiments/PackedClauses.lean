module
prelude
public import Std.Sat.CNF.Basic
import Init.Omega
import Init.Data.Nat.Lemmas

@[expose] public section

namespace W868.PackedClauses

open Std.Sat

def digit (l : Nat × Bool) : Nat := 2 * l.1 + (if l.2 then 1 else 0)

def unpackDigit (n : Nat) : Nat × Bool := (n / 2, decide (n % 2 = 1))

private theorem digit_inverse (l : Nat × Bool) : unpackDigit (digit l) = l := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [digit, unpackDigit] <;> omega

def pack (base : Nat) : CNF.Clause Nat → Nat
  | [] => 0
  | l :: ls => digit l + base * pack base ls

def unpack (base : Nat) : Nat → Nat → CNF.Clause Nat
  | 0, _ => []
  | n + 1, code => unpackDigit (code % base) :: unpack base n (code / base)

/-- The explicit width preserves initial and terminal zero digits. -/
theorem unpack_pack (base : Nat) (c : CNF.Clause Nat)
    (fits : ∀ l ∈ c, digit l < base) : unpack base c.length (pack base c) = c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    have h := fits l (by simp)
    have pos : 0 < base := Nat.zero_lt_of_lt h
    simp only [List.length_cons, pack, unpack]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, digit_inverse,
        Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt h, Nat.zero_add]
    apply congrArg (List.cons l)
    apply ih
    intro x hx
    exact fits _ (List.mem_cons_of_mem _ hx)

def decode (base : Nat) (rows : Array (Nat × Nat)) : CNF Nat :=
  ⟨rows.map fun p => unpack base p.1 p.2⟩

end W868.PackedClauses

#print axioms W868.PackedClauses.unpack_pack
