import RamseyPascalCore
import Mathlib.Data.Nat.Choose.Basic

namespace Erdos77Mesoscopic

private def pascalTriangle : Erdos77Pascal.Triangle where
  entry := Nat.choose
  zero := Nat.choose_zero_right
  diagonal := Nat.choose_self
  next := Nat.choose_succ_succ'
  monotone := fun k _ _ h => Nat.choose_le_choose k h

/-- The sharp two-strip Pascal comparison for the ordinary binomial coefficients. -/
theorem sharp_pascal_envelope (F : ℕ → ℕ → ℕ) (n D : ℕ)
    (row : ∀ a, F a 0 ≤ (n+a).choose a * D) (col : ∀ b, F 0 b ≤ (n+b).choose b * D)
    (step : ∀ a b, F (a+1) (b+1) ≤ F a (b+1) + F (a+1) b) (a b : ℕ) :
    F a b + (a+b).choose a * D ≤ ((n+a+b).choose a + (n+a+b).choose b) * D :=
  Erdos77Pascal.comparison pascalTriangle F n D row col step a b

/-- The pointwise greatest coefficient permitted by the exact boundary
values and Pascal's inequality. -/
def envelope (n a b : ℕ) : ℕ :=
  (n+a+b).choose a + (n+a+b).choose b - (a+b).choose a

theorem envelope_axes (n a : ℕ) :
    envelope n a 0 = (n+a).choose a ∧ envelope n 0 a = (n+a).choose a :=
  Erdos77Pascal.axes pascalTriangle n a

theorem envelope_pascal (n a b : ℕ) :
    envelope n (a+1) (b+1) = envelope n a (b+1) + envelope n (a+1) b :=
  Erdos77Pascal.pascal pascalTriangle n a b

end Erdos77Mesoscopic

#print axioms Erdos77Mesoscopic.sharp_pascal_envelope
#print axioms Erdos77Mesoscopic.envelope_axes
#print axioms Erdos77Mesoscopic.envelope_pascal
