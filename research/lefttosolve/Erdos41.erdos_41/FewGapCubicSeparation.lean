module
prelude
public import Init.Omega

@[expose] public section
namespace Erdos41.FewGapCubicSeparation

/-- The elementary square-root lower bound for the number of pair differences suffices,
including the cases of zero or one counted sites. -/
theorem small (m g H p : Nat) (late : p<H) (pairs : m*(m-1)/2≤g)
    (few : 216*p^2*g^3<H^2) : p*m^3<H := by
  cases Nat.lt_or_ge 1 m with
  | inr little =>
    have b := Nat.mul_le_mul_left p (Nat.pow_le_pow_left little 3)
    change p*m^3 ≤ p*1 at b
    rw [Nat.mul_one] at b
    omega
  | inl big =>
    have one := Nat.mul_le_mul_left m (show 1≤m-1 by omega)
    rw [Nat.mul_one] at one
    have twice := Nat.mul_le_mul_left m (show m≤2*(m-1) by omega)
    have normal : m*(2*(m-1))=2*(m*(m-1)) := Nat.mul_left_comm _ _ _
    rw [normal] at twice
    have mg : m^2≤6*g := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      omega
    have cube := Nat.pow_le_pow_left mg 3
    have upper := Nat.mul_le_mul_left (p^2) cube
    have changePower : (m^2)^3=(m^3)^2 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]
    have constant : p^2*(6*g)^3=216*p^2*g^3 := by
      rw [Nat.mul_pow]
      change p^2*(216*g^3)=216*p^2*g^3
      simp only [Nat.mul_comm,Nat.mul_left_comm]
    rw [changePower,←Nat.mul_pow,constant] at upper
    cases Nat.lt_or_ge (p*m^3) H with
    | inl done => exact done
    | inr bad =>
      have opposite := Nat.pow_le_pow_left bad 2
      omega

end Erdos41.FewGapCubicSeparation
#print axioms Erdos41.FewGapCubicSeparation.small
