import Mathlib

namespace W13Quintic

-- Finite residue checks. Draft, not kernel checked.
set_option maxHeartbeats 0 in
theorem q7_mod9_table :
    ∀ a c : Fin 9, (a.val = 2 ∨ a.val = 5 ∨ a.val = 8) →
      (c.val = 1 ∨ c.val = 2 ∨ c.val = 4 ∨ c.val = 5 ∨ c.val = 7 ∨ c.val = 8) →
      ((7 * (c.val * a.val)^4 + 2*a.val^5) % 9 = 2 ↔
        c.val = 2 ∨ c.val = 7) := by decide

set_option maxHeartbeats 0 in
theorem q7_no_13_fixed_mod9 :
    ∀ a : Fin 9, (a.val = 2 ∨ a.val = 5 ∨ a.val = 8) →
      (7*(1430*a.val)^4+2*a.val^5)%9 ≠ 2 := by decide

set_option maxHeartbeats 0 in
theorem q7_mod13_unit :
    ∀ a b : Fin 13, a.val ≠ 0 → b.val ≠ 0 →
      (7*b.val^4+2*a.val^5)%13=2 →
      a.val=4 ∨ a.val=6 ∨ a.val=10 := by decide

theorem q7_mod13_constant :
    ∀ a : Fin 13, (7+2*a.val^5)%13=2 ↔ a.val=10 := by decide

theorem q7_mod13_elevated :
    ∀ a : Fin 13, (11+2*a.val^5)%13=2 ↔ a.val=6 := by decide

theorem q11_mod5 :
    ∀ a : Fin 5, (11+2*a.val^5)%5=2 ↔ a.val=3 := by decide

theorem q11_mod7 :
    ∀ a : Fin 7, (11+2*a.val^5)%7=2 ↔ a.val=6 := by decide

#print axioms q7_mod9_table
#print axioms q7_no_13_fixed_mod9
#print axioms q7_mod13_unit
#print axioms q7_mod13_constant
#print axioms q7_mod13_elevated
#print axioms q11_mod5
#print axioms q11_mod7
end W13Quintic
