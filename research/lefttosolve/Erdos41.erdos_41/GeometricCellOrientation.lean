module
prelude
public import GeometricCellEndpoint
public import FirstCellNormalizedScalar
public import GeometricOffsetSignal

@[expose] public section
namespace Erdos41.GeometricCellOrientation
open SignedCellSequence GeometricCellSequence GeometricOffsetSignal

/-- Subtract the unique orientation missing on the zero offset using
its full maximum charge. -/
theorem correct (a c z W S R : Nat) (large : 35≤32*z)
    (lower : 32*z*a*W≤35*a*W+z*c*S) (oriented : 2*S≤R+30*W) :
    (2*a*(32*z-35)-30*c*z)*(30*W) ≤ (30*c*z)*R := by
  let H := 32*z-35
  let D := 30*c*z
  have key : H+35=32*z := by dsimp only [H]; omega
  have part : H*a*W≤z*c*S := by
    rw [←key,Nat.add_mul,Nat.add_mul] at lower
    omega
  have twice := Nat.mul_le_mul_left 60 part
  have lost := Nat.mul_le_mul_left D oriented
  have bound : (2*a*H)*(30*W)≤D*R+D*(30*W) := calc
    _ = 60*(H*a*W) := by grind
    _ ≤ 60*(z*c*S) := twice
    _ = D*(2*S) := by dsimp only [D]; grind
    _ ≤ D*(R+30*W) := lost
    _ = _ := Nat.mul_add _ _ _
  change (2*a*H-D)*(30*W)≤D*R
  rw [Nat.sub_mul]
  omega

theorem charge_factor (a b m n : Nat) :
    total (charge a b m) n=(b-a)*total (cellWeight a b m) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,ih,Nat.mul_add]
    unfold charge cellWeight u v
    grind

def oriented (f : Nat → Nat) (n : Nat) :=
  total (fun d => (if d=0 then 1 else 2)*f d) n

private theorem after_zero (f : Nat → Nat) (n : Nat) :
    2*total f (n+1)=oriented f (n+1)+f 0 := by
  induction n with
  | zero => simp [oriented,total]; omega
  | succ n ih =>
    change 2*(total f (n+1)+f (n+1)) =
      (oriented f (n+1)+(if n+1=0 then 1 else 2)*f (n+1))+f 0
    simp only [Nat.add_one_ne_zero,if_false,Nat.mul_add,ih]
    omega

theorem zerocap (a b m : Nat) (ab : a≤b) :
    cellWeight a b m 0≤30*b^(5*(m+1)) := by
  have calc0 := FirstCellNumerator.certified a b 1 0 ab
  have sq : FirstCellNumerator.numerator a b 1 0^2≤FirstCellNumerator.denominator b 1 0^2 := by
    simpa only [show 1^2+(1:Nat)*0+0^2=1 by decide,show (1+0:Nat)^2=1 by decide,
      Nat.one_mul] using calc0
  have np : FirstCellNumerator.numerator a b 1 0≤FirstCellNumerator.denominator b 1 0 := by
    rcases Nat.lt_or_ge (FirstCellNumerator.denominator b 1 0) (FirstCellNumerator.numerator a b 1 0) with bad|done
    · exact False.elim ((Nat.not_lt_of_ge sq) (Nat.pow_lt_pow_left bad (by decide)))
    · exact done
  have den : FirstCellNumerator.denominator b 1 0=30*b^5 := by
    simp [FirstCellNumerator.denominator]
  rw [den] at np
  have scalar := Nat.mul_le_mul_left (b^(5*m)) np
  simp only [cellWeight,Nat.sub_zero,Nat.pow_zero,Nat.one_pow,Nat.sub_self,Nat.mul_one]
  calc
    _ ≤ b^(5*m)*(30*b^5) := scalar
    _ = _ := by rw [show 5*(m+1)=5*m+5 by omega,Nat.pow_add]; grind

/-- End-to-end finite-cell integral estimate including orientation loss. -/
theorem lower (a b m z : Nat) (ab : a≤b) (large : 35≤32*z)
    (tail : z*u a (m+1)≤v b (m+1)) :
    FirstCellNormalizedScalar.endNum a b z*(30*b^(5*(m+1))) ≤
      FirstCellNormalizedScalar.endDen a b z*oriented (cellWeight a b m) (m+1) := by
  let f := cellWeight a b m
  have h := GeometricCellEndpoint.lower a b m z ab tail
  rw [charge_factor] at h
  have shape := after_zero f m
  have cap := zerocap a b m ab
  have gap : 2*total f (m+1)≤oriented f (m+1)+30*b^(5*(m+1)) := by
    rw [shape]
    exact Nat.add_le_add_left cap _
  apply correct a (b-a) z (b^(5*(m+1))) (total f (m+1))
    (oriented f (m+1)) large _ gap
  simpa only [Nat.mul_assoc] using h

end Erdos41.GeometricCellOrientation
#print axioms Erdos41.GeometricCellOrientation.correct
#print axioms Erdos41.GeometricCellOrientation.lower
