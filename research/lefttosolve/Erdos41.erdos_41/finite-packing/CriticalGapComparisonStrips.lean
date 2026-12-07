module
prelude
public import DirectedForwardScalar

@[expose] public section
namespace Erdos41.CriticalGapComparisonStrips

theorem coefficient (t : Nat) (large : 128≤t) :
    (t-32)*(t+1)^4 < (t-16)*t^4 := by
  let u := t-128
  have h : t=u+128 := by dsimp [u]; omega
  have h32 : t-32=u+96 := by omega
  have h16 : t-16=u+112 := by omega
  rw [h32,h16,h]
  have id : (u+112)*(u+128)^4 =
      (u+96)*(u+128+1)^4 + 3480174496 + 106708095*u +
        1226684*u^2 + 6266*u^3 + 12*u^4 := by grind only
  omega

/-- Two short intervals on opposite sides of a strict fractional decrease
retain a strict quantitative separation of the normalized values. -/
theorem compare (t a y x z G H : Nat) (large : 128≤t)
    (nearX : t*x≤(t+1)*a) (nearZ : t*y≤(t+1)*z)
    (initial : t*H*a^2 < (t-32)*G*y^2) :
    t*H*x^2 < (t-16)*G*z^2 := by
  have tp : 0<t := by omega
  have p : 0<(t+1)^2*t^2 := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos t)) (Nat.pow_pos tp)
  have h : t^4*(t*H*x^2) < t^4*((t-16)*G*z^2) := calc
    _ = t^2*(t*H)*(t*x)^2 := by grind only
    _ ≤ t^2*(t*H)*((t+1)*a)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nearX 2)
    _ = ((t+1)^2*t^2)*(t*H*a^2) := by grind only
    _ < ((t+1)^2*t^2)*((t-32)*G*y^2) := Nat.mul_lt_mul_of_pos_left initial p
    _ = (t+1)^2*(t-32)*G*(t*y)^2 := by grind only
    _ ≤ (t+1)^2*(t-32)*G*((t+1)*z)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nearZ 2)
    _ = (t-32)*(t+1)^4*G*z^2 := by grind only
    _ ≤ (t-16)*t^4*G*z^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_lt (coefficient t large)))
    _ = _ := by grind only
  apply Nat.lt_of_not_ge
  intro bad
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (t^4) bad)) h

/-- Scale an anchor drop by the common denominator of both comparison strips. -/
theorem rescale (L a R G H : Nat) (large : 0<L) (short : R≤a) (window : a≤L*R)
    (initial : 4*a*H*a^2 < (4*a-R)*G*(a+R)^2) :
    (128*L)*H*a^2 < (128*L-32)*G*(a+R)^2 := by
  have tpos : 0<128*L := by omega
  have ba : R≤4*a := by omega
  have bt : 32≤128*L := by omega
  have ha : 4*a=(4*a-R)+R := (Nat.sub_add_cancel ba).symm
  have ht : 128*L=(128*L-32)+32 := (Nat.sub_add_cancel bt).symm
  have wl : 128*a≤128*L*R := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 128 window
  have cross : (128*L)*(4*a-R) ≤ (128*L-32)*(4*a) := by
    have x : (128*L)*(4*a)=(128*L)*(4*a-R)+(128*L)*R := by
      calc
        _ = (128*L)*((4*a-R)+R) := by rw [←ha]
        _ = _ := Nat.mul_add .. 
    have y : (128*L)*(4*a)=(128*L-32)*(4*a)+128*a := by
      calc
        _ = ((128*L-32)+32)*(4*a) := by rw [←ht]
        _ = _ := by grind only
    omega
  have h : (4*a)*((128*L)*H*a^2) < (4*a)*((128*L-32)*G*(a+R)^2) := calc
    _ = (128*L)*(4*a*H*a^2) := by grind only
    _ < (128*L)*((4*a-R)*G*(a+R)^2) := Nat.mul_lt_mul_of_pos_left initial tpos
    _ = ((128*L)*(4*a-R))*G*(a+R)^2 := by grind only
    _ ≤ ((128*L-32)*(4*a))*G*(a+R)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cross)
    _ = _ := by grind only
  apply Nat.lt_of_not_ge
  intro bad
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left (4*a) bad)) h

end Erdos41.CriticalGapComparisonStrips
#print axioms Erdos41.CriticalGapComparisonStrips.coefficient
#print axioms Erdos41.CriticalGapComparisonStrips.compare
#print axioms Erdos41.CriticalGapComparisonStrips.rescale
