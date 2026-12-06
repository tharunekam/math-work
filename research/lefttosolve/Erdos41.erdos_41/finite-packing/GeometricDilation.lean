module

prelude
public import GeometricBinLedger

@[expose] public section
namespace Erdos41.GeometricDilation
open IntegerHistogram FiniteWindowDuality WindowEnergyExpansion FiniteRankWeightTest
open FiniteTestHistogram RankIntervals CubicGeometricCertificate GeometricBinLedger

def scale (c : Nat) (f : Nat → Nat) (j : Nat) : Nat := c*f j

theorem bin (a : Nat) (K : Nat → Nat) (j : Nat) :
    binWidth (scale a K) j=(a:Int)*binWidth K j := by
  unfold binWidth scale
  rw [←Nat.mul_sub,cast_mul]

theorem quartic (a J : Nat) (K W : Nat → Nat) :
    CubicGeometricCertificate.quartic J (scale a K) W=
      (a:Int)*CubicGeometricCertificate.quartic J K W := by
  unfold CubicGeometricCertificate.quartic
  rw [←FiniteWindowDuality.total_left]
  apply total_congr
  intro j _
  rw [bin,Int.mul_assoc]

theorem signal (a J : Nat) (K W G : Nat → Nat) (selection : Nat → Nat → Option Nat) :
    CubicGeometricCertificate.signal J (scale a K) W G selection =
      (a:Int)^2*CubicGeometricCertificate.signal J K W G selection := by
  unfold CubicGeometricCertificate.signal
  rw [←FiniteWindowDuality.total_left]
  apply total_congr
  intro p _
  rw [bin,bin]
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  ac_rfl

theorem width_scale (a H J : Nat) (T G : Nat → Nat) (j : Nat) :
    width (cell (scale a T) G (a*H) J j)=a*width (cell T G H J j) := by
  by_cases last : j=J
  · subst j
    have id (t h : Nat) : ((t:Int)-(-(h:Int))).toNat=t+h := by omega
    simp only [width,cell,if_true,scale,id,Nat.mul_add]
  · have id (t h : Nat) : ((t:Int)-(h:Int)).toNat=t-h := by omega
    simp only [width,cell,if_neg last,scale,id,Nat.mul_sub]

theorem norm (a H J : Nat) (T G : Nat → Nat) :
    testNorm (a*H) J (scale a T) G=(a:Int)*testNorm H J T G := by
  unfold testNorm cells
  rw [total_map,total_map,←FiniteWindowDuality.total_left]
  apply total_congr
  intro j _
  change (width (cell (scale a T) G (a*H) J j):Int)*(G j:Int)^2=
    (a:Int)*((width (cell T G H J j):Int)*(G j:Int)^2)
  rw [width_scale,cast_mul,Int.mul_assoc]

def naturalNoise (H N Q M : Nat) : Nat :=
  H*H*(8*Q)+(4*N^3)*(4*M)*H

theorem cast_noise (H N Q M : Nat) : (naturalNoise H N Q M:Int)=noise H N (Q:Int) M := by
  unfold naturalNoise noise
  simp only [cast_add,cast_mul,cast_pow]
  rfl

/-- An integer dilation of ranks by a and of physical centers by b pays
at most p/q times the fourth power of the rank dilation after normalization.
The exceptional shared-coordinate term carries one fewer rank factor. -/
theorem numeric (H N Q M C S a b p q : Nat) (apos : 0<a) (bpos : 0<b)
    (_qpos : 0<q) (qp : q≤p) (scale_ok : q*b≤p*a^3)
    (base : p*(naturalNoise H N Q M*C)<q*(H*S)^2) :
    naturalNoise (b*H) (a*N) (a*Q) M*(b*C)<((b*H)*(a^2*S))^2 := by
  let prim := H*H*(8*Q)*C
  let shared := (4*N^3)*(4*M)*H*C
  have old : naturalNoise H N Q M*C=prim+shared := by
    unfold naturalNoise prim shared
    grind
  have fresh : naturalNoise (b*H) (a*N) (a*Q) M*(b*C)=
      b^2*a*(b*prim)+b^2*a^3*shared := by
    unfold naturalNoise prim shared
    grind
  have cap1 : q*(b^2*a*(b*prim))≤(b^2*a^4)*(p*prim) := by
    have h := Nat.mul_le_mul_right (b^2*a*prim) scale_ok
    calc
      _ = (q*b)*(b^2*a*prim) := by grind
      _ ≤ (p*a^3)*(b^2*a*prim) := h
      _ = _ := by grind
  have qpa : q≤p*a := by
    have h := Nat.mul_le_mul_left p (by omega : 1≤a)
    omega
  have cap2 : q*(b^2*a^3*shared)≤(b^2*a^4)*(p*shared) := by
    have h := Nat.mul_le_mul_right (b^2*a^3*shared) qpa
    calc
      _ = q*(b^2*a^3*shared) := rfl
      _ ≤ (p*a)*(b^2*a^3*shared) := h
      _ = _ := by grind
  have cap := Nat.add_le_add cap1 cap2
  have upper : q*(naturalNoise (b*H) (a*N) (a*Q) M*(b*C))≤
      (b^2*a^4)*(p*(naturalNoise H N Q M*C)) := by
    rw [fresh,old,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    exact cap
  have factor : 0<b^2*a^4 := Nat.mul_pos (Nat.pow_pos bpos) (Nat.pow_pos apos)
  have strict := Nat.mul_lt_mul_of_pos_left base factor
  have h := Nat.lt_of_le_of_lt upper strict
  have id : (b^2*a^4)*(q*(H*S)^2)=q*((b*H)*(a^2*S))^2 := by grind
  rw [id] at h
  by_cases final : naturalNoise (b*H) (a*N) (a*Q) M*(b*C)<((b*H)*(a^2*S))^2
  · exact final
  · have opposite := Nat.mul_le_mul_left q (Nat.le_of_not_lt final)
    omega

end Erdos41.GeometricDilation
#print axioms Erdos41.GeometricDilation.quartic
#print axioms Erdos41.GeometricDilation.signal
#print axioms Erdos41.GeometricDilation.norm
#print axioms Erdos41.GeometricDilation.numeric
