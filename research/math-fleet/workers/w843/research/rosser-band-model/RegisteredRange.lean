import RealFiveHalves

namespace Fleet687.Rosser.HornerBound

open Asymptotics Filter

/-- The exact pair of functions and atTop filter in the registered
part (iii), over the exponent interval reached by the elementary proof. -/
theorem registered_exponent_range (numbers : Horner.roots 1229 511 3 25 = (30358820,25214538)) :
    ∀ ε : ℝ, 3/2≤ε →
      (fun x : ℕ ↦ (Erdos687.Y x : ℝ)) =O[atTop] (fun x : ℕ ↦ (x : ℝ)^(1+ε)) := by
  obtain ⟨K,positive,estimate⟩ := epsilon_at_least_three_halves numbers
  intro ε he
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with x hx
  change ‖(Erdos687.Y x:ℝ)‖≤K*‖(x:ℝ)^(1+ε)‖
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact estimate ε he x hx

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.registered_exponent_range
