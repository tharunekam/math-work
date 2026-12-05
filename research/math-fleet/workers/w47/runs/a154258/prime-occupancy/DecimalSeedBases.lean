module

prelude
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic

@[expose] public section

namespace A154258.Decimal

/-- Consecutive Fibonacci numbers, with values 0 and 1 at the origin. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let (a, b) := fibPair n
    (b, a + b)

/-- A step of Q²⁰ has its first coordinate derivative F_n + 3 F_(n+1)
modulo 5. These are all units through the full base period. -/
theorem every_quinary_derivative_is_a_unit :
    (List.range 20).all (fun n =>
      let (a, b) := fibPair n
      (a + 3 * b) % 5 != 0) = true := by decide

/-- Each of the four fixed index classes realizes every residue modulo 5. -/
theorem quinary_base_covers_with_fixed_index_mod_four :
    (List.range 4).all (fun c =>
      (List.range 5).all (fun r =>
        (List.range 20).any (fun n =>
          n % 4 == c && (fibPair n).1 % 5 == r))) = true := by decide

theorem binary_base :
    (fibPair 2).1 % 4 = 1 ∧ (fibPair 4).1 % 4 = 3 := by decide

/-- For the pair in the order (F_n, F_(n+1)), Q has rows (0,1),(1,1).
Q^k has rows (F_(k-1),F_k),(F_k,F_(k+1)). -/
theorem matrix_power_six :
    (fibPair 5).1 % 8 = 5 ∧ (fibPair 6).1 % 8 = 0 ∧
    (fibPair 7).1 % 8 = 5 := by decide

theorem matrix_power_twenty :
    (fibPair 19).1 % 25 = 6 ∧ (fibPair 20).1 % 25 = 15 ∧
    (fibPair 21).1 % 25 = 21 := by decide

end A154258.Decimal

#print axioms A154258.Decimal.every_quinary_derivative_is_a_unit
#print axioms A154258.Decimal.quinary_base_covers_with_fixed_index_mod_four
#print axioms A154258.Decimal.binary_base
#print axioms A154258.Decimal.matrix_power_six
#print axioms A154258.Decimal.matrix_power_twenty

