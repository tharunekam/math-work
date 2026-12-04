import FactorGuard
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
namespace SevenHigh.FactorPilot

theorem proper_false {p : Nat} (hp : p.Prime) (d : Nat) :
    (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false := by
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

theorem comp_false {p : Nat} (hp : p.Prime) : comp p = false := by
  have h : SevenArith.comp p = false := proper_false hp _
  simp only [comp, h, Bool.false_or]
  exact proper_false hp _

end SevenHigh.FactorPilot
#print axioms SevenHigh.FactorPilot.comp_false
