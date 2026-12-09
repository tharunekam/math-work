import Mathlib.Data.ZMod.Basic

/-! Short, entirely kernel-reduced certificates for powers in ZMod. Bits are
little endian. Both the exponent and each modular square are natural numbers. -/
namespace ModularPowerBits

def exponent : List Bool → ℕ
  | [] => 0
  | false :: rest => let e := exponent rest; e+e
  | true :: rest => let e := exponent rest; e+e+1

def remainder (m a : ℕ) : List Bool → ℕ
  | [] => 1
  | false :: rest => let r := remainder m a rest; (r*r)%m
  | true :: rest => let r := remainder m a rest; (r*r*a)%m

theorem correct (m a : ℕ) (bits : List Bool) :
    ((remainder m a bits : ℕ) : ZMod m) = (a : ZMod m)^(exponent bits) := by
  induction bits with
  | nil => simp [remainder,exponent]
  | cons b bs ih =>
    cases b <;> simp [remainder,exponent,ZMod.natCast_mod,ih,pow_add]

theorem certified {m a e r : ℕ} (bits : List Bool) (he : exponent bits=e)
    (hr : remainder m a bits=r) : (a : ZMod m)^e=(r : ZMod m) := by
  rw [←he,←hr]
  exact (correct m a bits).symm

end ModularPowerBits
