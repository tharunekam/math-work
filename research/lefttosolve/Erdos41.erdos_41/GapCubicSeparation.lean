module
prelude
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.GapCubicSeparation

/-- A large unsigned gap count forces a small old-site count at the same physical length. -/
theorem small (m g H p : Nat) (late : p < H)
    (pack : (m-1)*g ≤ 2*(H+H+1)) (rich : 1728*p*H^2 < g^3) : p*m^3<H := by
  cases Nat.lt_or_ge 1 m with
  | inr little =>
    have bound := Nat.pow_le_pow_left little 3
    have mul := Nat.mul_le_mul_left p bound
    change p*m^3≤p*1 at mul
    rw [Nat.mul_one] at mul
    omega
  | inl big =>
    have double := Nat.mul_le_mul_right g (show m≤2*(m-1) by omega)
    rw [Nat.mul_assoc] at double
    have mg : m*g≤12*H := by omega
    have upper := Nat.pow_le_pow_left mg 3
    have pos : 0<m^3 := Nat.pow_pos (by omega)
    have strict := Nat.mul_lt_mul_of_pos_left rich pos
    cases Nat.lt_or_ge (p*m^3) H with
    | inl done => exact done
    | inr bad =>
      have lower := Nat.mul_le_mul_right (1728*H^2) bad
      have one : (12*H)^3=1728*H^3 := by rw [Nat.mul_pow]
      have two : m^3*g^3=(m*g)^3 := (Nat.mul_pow m g 3).symm
      have three : m^3*(1728*p*H^2)=(p*m^3)*(1728*H^2) := by simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
      have four : H*(1728*H^2)=1728*H^3 := by rw [Nat.pow_succ H 2]; simp only [Nat.mul_comm,Nat.mul_assoc]
      rw [one] at upper
      rw [two,three] at strict
      rw [four] at lower
      omega

end Erdos41.GapCubicSeparation
#print axioms Erdos41.GapCubicSeparation.small
