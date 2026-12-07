module
prelude
public import Init.Data.Nat.Lemmas
public import Init.RCases

@[expose] public section
namespace Erdos41.RightTerminalWindow

private theorem scaled_cube (P Q s a x k : Nat) (kp : 0 < k)
    (input : P*x^3 ≤ Q*k^3) (rates : Q*s^3 < P*a^3) : s*x < a*k := by
  apply Nat.lt_of_not_ge
  intro reverse
  have cubes := Nat.pow_le_pow_left reverse 3
  simp only [Nat.mul_pow] at cubes
  have chain : (Q*s^3)*k^3 < (Q*s^3)*k^3 := calc
    (Q*s^3)*k^3 < (P*a^3)*k^3 := Nat.mul_lt_mul_of_pos_right rates (Nat.pow_pos kp)
    _ = P*(a^3*k^3) := Nat.mul_assoc _ _ _
    _ ≤ P*(s^3*x^3) := Nat.mul_le_mul_left _ cubes
    _ = s^3*(P*x^3) := Nat.mul_left_comm _ _ _
    _ ≤ s^3*(Q*k^3) := Nat.mul_le_mul_left _ input
    _ = (Q*s^3)*k^3 := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  exact Nat.lt_irrefl _ chain

/-- Once N≥62500³, the signed B₃ growth bound preserves the unit
shortfall all the way through N+floor(N/2448). The integer counts at
the two times are x and y. -/
theorem right (N T x y : Nat) (large : 62500^3 ≤ N)
    (low : 1544247915653983*x^3 < 1000000000000000*N)
    (after : N ≤ T) (width : 2448*(T-N) ≤ N) (ordered : x ≤ y)
    (growth : (y-x-1)^3 ≤ 6*(T-N)) : y^3 < T := by
  apply Nat.lt_of_not_ge
  intro fails
  have magnitude : N ≤ y^3 := Nat.le_trans after fails
  have ylarge : 62500 ≤ y := by
    apply Nat.le_of_not_lt
    intro small
    exact Nat.not_lt_of_ge (Nat.le_trans large magnitude)
      (Nat.pow_lt_pow_left small (by decide : (3 : Nat) ≠ 0))
  have yp : 0 < y := Nat.lt_of_lt_of_le (by decide : 0 < 62500) ylarge
  have old := Nat.le_trans low.le (Nat.mul_le_mul_left 1000000000000000 magnitude)
  have inc : 2448*(y-x-1)^3 ≤ 6*y^3 := by
    have g := Nat.mul_le_mul_left 2448 growth
    have w := Nat.mul_le_mul_left 6 (Nat.le_trans width magnitude)
    omega
  have a := scaled_cube _ _ 1000000 865156 x y yp old (by decide +kernel)
  have b := scaled_cube _ _ 1000000 134828 (y-x-1) y yp inc (by decide +kernel)
  have split : y ≤ x + (y-x-1) + 1 := by omega
  omega

end Erdos41.RightTerminalWindow
#print axioms Erdos41.RightTerminalWindow.right
