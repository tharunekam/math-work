prelude
import WitegForest
import WitegFractionRat

namespace WitegForest

theorem factor_value (n : Nat) : Fraction.value (factor n) = ((n+1 : Nat) : Rat) / n := by
  exact Fraction.value_eq_div _

theorem target_value : Fraction.value target = (4196191 : Rat) / 4194304 := by
  exact Fraction.value_eq_div _

/-- The repeated-prime cap stored by makeConfig has the three Euler factors
at exactly the registered lower exponent bounds. -/
theorem base_value (w zExp : Nat) (mode : Mode) (hw : 0 < w) :
    Fraction.value (makeConfig w zExp mode).base =
      Fraction.value (factor (2^128)) * Fraction.value (factor (w^32)) *
        Fraction.value (factor ((2^zExp)^2)) := by
  change Fraction.value (Fraction.product [factor (2^128),factor (w^32),factor ((2^zExp)^2)]) = _
  rw [Fraction.value_product]
  · simp only [Fraction.ratProduct,Rat.mul_one,Rat.mul_assoc]
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.two_pow_pos 128
    · exact Nat.pow_pos hw
    · exact Nat.pow_pos (Nat.two_pow_pos _)

end WitegForest
