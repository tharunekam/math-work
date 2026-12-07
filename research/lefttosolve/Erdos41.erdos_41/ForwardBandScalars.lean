module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.ForwardBandScalars

/-- Count pairs and then place the same gap set against all old anchors. -/
theorem upper (m g t : Nat) (pos : 0<t) (pairs : m*(m-1)/2≤g)
    (budget : (m-1)*g≤2*(t^3+t^3+1)) : m≤5*t := by
  cases Nat.lt_or_ge 1 m with
  | inr => omega
  | inl big =>
    have twice := Nat.mul_le_mul_left m (show m≤2*(m-1) by omega)
    rw [Nat.mul_left_comm m 2] at twice
    have one := Nat.mul_le_mul_left m (show 1≤m-1 by omega)
    rw [Nat.mul_one] at one
    have mg : m^2≤6*g := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      omega
    have prod := Nat.mul_le_mul (show m≤2*(m-1) by omega) mg
    have ident : 2*(m-1)*(6*g)=12*((m-1)*g) := by
      rw [Nat.mul_mul_mul_comm]
    have left : m*m^2=m^3 := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
    rw [ident,left] at prod
    have tp : 0<t^3 := Nat.pow_pos pos
    have c : m^3 ≤ (5*t)^3 := by
      rw [Nat.mul_pow]
      change m^3 ≤ 125*t^3
      omega
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp c

/-- A lower cubic count throughout the ray and the universal upper bound create many
distinct anchors in each sufficiently dilated cubic band. -/
theorem band (m n t p : Nat) (upper : m≤5*t)
    (lower : ((8*(p+1))*t)^3 ≤ p*n^3) : t≤n-m := by
  have lift := Nat.mul_le_mul_right (n^3) (Nat.le_self_pow (by decide : 3 ≠ 0) (p+1))
  have small := Nat.mul_le_mul_right (n^3) (show p≤p+1 by omega)
  rw [← Nat.mul_pow] at lift
  have h := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    (Nat.le_trans lower (Nat.le_trans small lift))
  have reorder : 8*(p+1)*t=(p+1)*(8*t) := by
    rw [Nat.mul_comm 8,Nat.mul_assoc]
  rw [reorder] at h
  have back := Nat.le_of_mul_le_mul_left h (Nat.succ_pos p)
  omega

end Erdos41.ForwardBandScalars
#print axioms Erdos41.ForwardBandScalars.upper
#print axioms Erdos41.ForwardBandScalars.band
