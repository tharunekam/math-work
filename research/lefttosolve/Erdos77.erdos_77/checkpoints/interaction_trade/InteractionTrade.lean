import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Erdos77InteractionTrade

variable {I J : Type*}

/-- Endpoint weights with one multiplicative interaction. -/
def weight (a f : I → ℝ) (b g : J → ℝ) (i : I) (j : J) : ℝ :=
  a i + b j + f i * g j

/-- The diagonal cost minus the off-diagonal cost on four endpoints. -/
def trade (w : I → J → ℝ) (i i' : I) (j j' : J) : ℝ :=
  w i j + w i' j' - w i j' - w i' j

theorem trade_weight (a f : I → ℝ) (b g : J → ℝ) (i i' : I) (j j' : J) :
    trade (weight a f b g) i i' j j' = (f i - f i') * (g j - g j') := by
  unfold trade weight
  ring

/-- Changing the row pair and column pair independently yields a vanishing minor. -/
theorem trade_minor (a f : I → ℝ) (b g : J → ℝ)
    (i i' u u' : I) (j j' v v' : J) :
    trade (weight a f b g) i i' j j' * trade (weight a f b g) u u' v v' =
      trade (weight a f b g) i i' v v' * trade (weight a f b g) u u' j j' := by
  simp only [trade_weight]
  ring

/-- Four products on a two-by-two grid multiply to a square. -/
theorem four_products_eq_square (x y u v : ℝ) :
    (x * u) * (x * v) * (y * u) * (y * v) = (x * y * u * v) ^ 2 := by
  ring

theorem no_three_positive_one_negative (x y u v : ℝ) :
    ¬ (0 < x * u ∧ 0 < x * v ∧ 0 < y * u ∧ y * v < 0) := by
  rintro ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩
  have hneg := mul_neg_of_pos_of_neg (mul_pos (mul_pos h₀₀ h₀₁) h₁₀) h₁₁
  rw [four_products_eq_square] at hneg
  exact (not_lt_of_ge (sq_nonneg _)) hneg

/-- A checkerboard of two requested row-pair trades and two column-pair
trades cannot have three positive signs and one negative sign under `weight`. -/
theorem no_three_positive_one_negative_trade (a f : I → ℝ) (b g : J → ℝ)
    (i i' u u' : I) (j j' v v' : J) :
    ¬ (0 < trade (weight a f b g) i i' j j' ∧
       0 < trade (weight a f b g) i i' v v' ∧
       0 < trade (weight a f b g) u u' j j' ∧
       trade (weight a f b g) u u' v v' < 0) := by
  simp only [trade_weight]
  exact no_three_positive_one_negative _ _ _ _

end Erdos77InteractionTrade

#print axioms Erdos77InteractionTrade.trade_weight
#print axioms Erdos77InteractionTrade.trade_minor
#print axioms Erdos77InteractionTrade.four_products_eq_square
#print axioms Erdos77InteractionTrade.no_three_positive_one_negative
#print axioms Erdos77InteractionTrade.no_three_positive_one_negative_trade
