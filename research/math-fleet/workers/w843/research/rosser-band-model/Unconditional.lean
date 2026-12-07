import RegisteredRange
import HornerFull

namespace Fleet687.Rosser

open Asymptotics Filter

theorem verified_half_five : ∃ C : ℕ, ∀ x : ℕ, 2≤x → (Erdos687.Y x)^2 ≤ C*x^5 :=
  HornerBound.uniform_five_halves Horner.full_25_bits

theorem verified_registered_range :
    ∀ ε : ℝ, 3/2≤ε →
      (fun x : ℕ ↦ (Erdos687.Y x : ℝ)) =O[atTop] (fun x : ℕ ↦ (x : ℝ)^(1+ε)) :=
  HornerBound.registered_exponent_range Horner.full_25_bits

end Fleet687.Rosser

#print axioms Fleet687.Rosser.verified_half_five
#print axioms Fleet687.Rosser.verified_registered_range
