import FrozenSieve
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
namespace SevenHigh.FrozenSieve

theorem comp_false {p : Nat} (hp : p.Prime) : comp p = false := by
  let d := divisor p
  change (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

end SevenHigh.FrozenSieve
#print axioms SevenHigh.FrozenSieve.comp_false
