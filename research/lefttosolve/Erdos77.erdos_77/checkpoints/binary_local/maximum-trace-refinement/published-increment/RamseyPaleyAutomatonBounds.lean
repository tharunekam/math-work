prelude
import RamseyPaleyAutomaton
import Init.Data.AC
import Init.Data.Nat.Lemmas

namespace Erdos77PaleyAutomaton

private theorem weight_rec (c b n : Nat) : c*(b^(n+2)*count (n+2)) =
    4*b*(c*(b^(n+1)*count (n+1))) + b*b*(c*(b^n*count n)) := by
  rw [counts.2.2,Nat.mul_add,Nat.mul_add]
  simp only [Nat.pow_succ]
  congr 1 <;> ac_rfl

private theorem power_step (a b n : Nat) : a^n*(4*a*b+b*b) =
    4*b*a^(n+1) + b*b*a^n := by
  rw [Nat.mul_add,Nat.pow_succ]
  congr 1 <;> ac_rfl

/-- Rational lower witnesses for the all-length code order. -/
theorem rate_lower (a b c : Nat) (zero : 1 ≤ c) (one : a ≤ c*(b*4))
    (quad : a*a ≤ 4*a*b+b*b) : ∀ n, a^n ≤ c*(b^n*count n)
  | 0 => by simpa [counts.1] using zero
  | 1 => by simpa [counts.2.1] using one
  | n+2 => calc
      _ = a^n*(a*a) := by rw [Nat.pow_add,Nat.pow_two]
      _ ≤ a^n*(4*a*b+b*b) := Nat.mul_le_mul_left _ quad
      _ = _ := power_step a b n
      _ ≤ 4*b*(c*(b^(n+1)*count (n+1))) + b*b*(c*(b^n*count n)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (rate_lower a b c zero one quad (n+1)))
          (Nat.mul_le_mul_left _ (rate_lower a b c zero one quad n))
      _ = _ := (weight_rec c b n).symm

/-- Rational upper witnesses for the order of this explicit code family. -/
theorem rate_upper (a b : Nat) (one : b*4 ≤ a) (quad : 4*a*b+b*b ≤ a*a) :
    ∀ n, b^n*count n ≤ a^n
  | 0 => by simp [counts.1]
  | 1 => by simpa [counts.2.1] using one
  | n+2 => calc
      _ = 4*b*(b^(n+1)*count (n+1)) + b*b*(b^n*count n) := by simpa using weight_rec 1 b n
      _ ≤ 4*b*a^(n+1) + b*b*a^n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (rate_upper a b one quad (n+1)))
          (Nat.mul_le_mul_left _ (rate_upper a b one quad n))
      _ = _ := (power_step a b n).symm
      _ ≤ a^n*(a*a) := Nat.mul_le_mul_left _ quad
      _ = _ := by rw [Nat.pow_add,Nat.pow_two]

/-- Explicit millionth-width enclosure of the growth rate, with both finite inequalities. -/
theorem millionth_enclosure (n : Nat) :
    4236067^n ≤ 2*(1000000^n*count n) ∧ 1000000^n*count n ≤ 4236068^n :=
  ⟨rate_lower _ _ _ (by decide) (by decide) (by decide) n,
    rate_upper _ _ (by decide) (by decide) n⟩

end Erdos77PaleyAutomaton
#print axioms Erdos77PaleyAutomaton.rate_lower
#print axioms Erdos77PaleyAutomaton.rate_upper
#print axioms Erdos77PaleyAutomaton.millionth_enclosure
