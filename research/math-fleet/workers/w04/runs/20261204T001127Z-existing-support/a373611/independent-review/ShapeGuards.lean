import ReflectiveRoot
import SourceDefinition
import Mathlib.Data.Int.Notation

namespace ArithmeticShapeAudit
open OMA.W06Research.A373611
local notation "P" => OMA.S_oeis_a373611.polygonal

example : polygonal = P := rfl
example : P 0 = 0 := rfl

example (m k : ℕ) (positive : 1 ≤ m) (range : k < m + m)
    (residue : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 4) :
    ∃ l : ℕ, l < 2*m ∧ 14*l ≤ 22*m + 5 ∧ (m : ℤ) ∣ (P l : ℤ) - (P k : ℤ) :=
  reflected_small_root m k positive (by omega) residue

example (k : ℕ) (hk : k < 2) :
    ∃ l : ℕ, l < 2 ∧ 14*l ≤ 27 ∧ (1 : ℤ) ∣ (P l : ℤ) - (P k : ℤ) := by
  exact reflected_small_root 1 k (by decide) hk (by decide)

#print axioms OMA.W06Research.A373611.twice_polygonal_int
#print axioms OMA.W06Research.A373611.polygonal_reflection_dvd
#print axioms OMA.W06Research.A373611.reflection_pair
#print axioms OMA.W06Research.A373611.small_reflected_root
#print axioms OMA.W06Research.A373611.reflection_choice
#print axioms OMA.W06Research.A373611.reflected_small_root
example (m l : ℕ) (hm : 1 ≤ m) (h : 14*l ≤ 22*m + 5) :
    14 * P l + 11*m + 6 ≤ 121*m^2 :=
  reflected_value_bound m l hm h

example (m k : ℕ) (hm : 1 ≤ m) (hk : k < 2*m)
    (hr : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 4) :
    ∃ l : ℕ, l < 2*m ∧ 14*l ≤ 22*m + 5 ∧
      14 * P l + 11*m + 6 ≤ 121*m^2 ∧ (m : ℤ) ∣ (P l : ℤ) - (P k : ℤ) :=
  reflected_root_with_value_bound m k hm hk hr

-- The linear correction can attain equality for the value bound, whose modulus is unrestricted.
example : 14*5 ≤ 22*3 + 5 ∧ 14 * P 5 + 11*3 + 6 = 121*3^2 := by decide

#print axioms OMA.W06Research.A373611.polygonal_square
#print axioms OMA.W06Research.A373611.reflected_value_bound
#print axioms OMA.W06Research.A373611.reflected_root_with_value_bound
end ArithmeticShapeAudit
