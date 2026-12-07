module
prelude
public import GeometricCellSequence

@[expose] public section
namespace Erdos41.GeometricCellEndpoint
open FirstCellTelescope GeometricCellSequence SignedCellSequence

/-- The full offset target, including the finite endpoint retained
after the last rank. z is any integral reciprocal bound on its scale. -/
theorem lower (a b m z : Nat) (ab : a≤b)
    (tail : z*u a (m+1)≤v b (m+1)) :
    32*z*a*b^(5*(m+1))≤35*a*b^(5*(m+1))+z*total (charge a b m) (m+1) := by
  let U := u a (m+1)
  let V := v b (m+1)
  let W := b^(5*(m+1))
  let T := total (charge a b m) (m+1)
  have uv : U≤V := Nat.pow_le_pow_left ab _
  have step := telescoped a b m ab
  have lp : pos a b m 0 = 35*(a*W) := by
    simp [pos,u,v,endpointPos,W] <;> grind
  have ln : neg a b m 0 = 3*(a*W) := by
    simp [neg,u,endpointNeg,W] <;> grind
  have rp : pos a b m (m+1) = a*endpointPos U V := by simp [pos,U,V]
  have rn : neg a b m (m+1) = a*endpointNeg U := by simp [neg,U]
  rw [lp,ln,rp,rn] at step
  have sq := Nat.pow_le_pow_left uv 2
  have cubic : U^3*V^2≤U*V^4 := calc
    _ = (U*V^2)*U^2 := by grind
    _ ≤ (U*V^2)*V^2 := Nat.mul_le_mul_left _ sq
    _ = _ := by grind
  have cap : endpointPos U V≤35*(U*V^4) := by
    unfold endpointPos
    grind
  have multiply := Nat.mul_le_mul_left a cap
  have coarse : 32*(a*W)≤35*(a*U*V^4)+T := by
    change 35*(a*W)+a*endpointNeg U≤a*endpointPos U V+3*(a*W)+T at step
    rw [show a*(35*(U*V^4))=35*(a*U*V^4) by grind] at multiply
    omega
  have powV : V^5=W := by
    dsimp only [V,W,v]
    rw [←Nat.pow_mul]
    congr 1
    omega
  change z*U≤V at tail
  have narrow := Nat.mul_le_mul_right (35*a*V^4) tail
  have final : z*(35*(a*U*V^4))≤35*(a*W) := calc
    _ = z*U*(35*a*V^4) := by grind
    _ ≤ V*(35*a*V^4) := narrow
    _ = 35*(a*V^5) := by grind
    _ = _ := by rw [powV]
  have scaled := Nat.mul_le_mul_left z coarse
  rw [Nat.mul_add] at scaled
  change 32*z*a*W≤35*a*W+z*T
  calc
    _ = z*(32*(a*W)) := by grind
    _ ≤ z*(35*(a*U*V^4))+z*T := scaled
    _ ≤ 35*(a*W)+z*T := Nat.add_le_add_right final _
    _ = _ := by grind

end Erdos41.GeometricCellEndpoint
#print axioms Erdos41.GeometricCellEndpoint.lower
