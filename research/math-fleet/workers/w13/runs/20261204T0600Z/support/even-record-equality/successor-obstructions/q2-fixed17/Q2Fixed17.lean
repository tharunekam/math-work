import Mathlib
namespace W13Q2Fixed17

-- Finite modular cores; ordinary-math bridge and all-shift classification in README.
-- Draft only: not compiled in this environment.
theorem mod31_t19 (a : Fin 31) (ha : a.val ≠ 0) :
    (2 * (6^18 % 31) + 2*(a.val^6 % 31)+29)%31 ∈
      ([1,2,4,8,16] : List Nat) := by
  interval_cases a <;> simp_all <;> decide

theorem mod31_t29 (a : Fin 31) (ha : a.val ≠ 0) :
    (2 * (6^28 % 31) + 2*(a.val^6 % 31)+29)%31 ∈
      ([2,18,19,21,25] : List Nat) := by
  interval_cases a <;> simp_all <;> decide

theorem rejected31_rows :
    ∀ j ∈ ([1,2,4,8,16,18] : List Nat),
      j+2 < 2*(31*j).divisors.card := by decide

theorem lifted17_rows :
    ∀ j ∈ ([14,28,30] : List Nat),
      j+2 < 2*(289*j).divisors.card := by decide

theorem lifted17_residues :
    ∀ a : Fin 289, a.val ∈ ([45,244,37,252,123,166] : List Nat) →
    (2*(a.val^6 % 289)+287)%289 ∈ ([14,28,30] : List Nat) := by decide

#print axioms mod31_t19
#print axioms mod31_t29
#print axioms rejected31_rows
#print axioms lifted17_rows
#print axioms lifted17_residues
end W13Q2Fixed17
