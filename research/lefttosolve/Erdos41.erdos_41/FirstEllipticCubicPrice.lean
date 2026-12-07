module
prelude
public import FirstEllipticDiagonal
public import GeometricNormalizedSeparation
public import ParameterizedPairGrid

@[expose] public section
namespace Erdos41.FirstEllipticCubicPrice
open FirstCellNormalizedScalar

def G := 4*M+6*A
def p : Nat := 1506577056202085
def q : Nat := 1000000000000000

private theorem radii : RefinedEllipticScalar.accuracy 2*kept^2 ≤
    (RefinedEllipticScalar.accuracy 2-1)*(radius-2)^2 := by decide +kernel

private theorem room (d : Nat) (dm : d≤M) : 6*MinimalGeometricShift.shift B d+4*d≤G := by
  have hs : MinimalGeometricShift.shift B d≤A := MinimalGeometricShift.bounded B d
  unfold G
  omega

def data : ParameterizedPairGrid.Data where
  A := A
  B := B
  J := J
  M := M
  E := G
  D := radius
  shift := MinimalGeometricShift.shift B
  coeff := FirstEllipticDiagonal.coeff B 2 radius
  positive := by decide
  ordered := by decide
  nonempty := by decide
  room := by decide +kernel
  smooth := by decide +kernel
  safe := fun d _ => MinimalGeometricShift.valid B d
  exponents := by
    intro d hd
    have h := room d hd
    constructor <;> omega
  disk := by
    intro d _
    exact (GeometricRadialCoefficients.angle (B^(2*d)) (A^(2*d)) 2 radius kept
      (Nat.pow_le_pow_left (by decide : B≤A) _) (Nat.pow_pos (by decide : 0<A))
      (by decide) radii).1

private theorem transferred_tail (b a m k z : Nat) (aa : b+1=a) (zz : 4^k=z)
    (long : k*(b+1)≤m+1) :
    z*GeometricCellSequence.u (b^2) (m+1)≤GeometricCellSequence.v (a^2) (m+1) := by
  subst a
  subst z
  exact GeometricOffsetPowers.tail b k (m+1) long

private theorem literal (v : ParameterizedPairGrid.Data) (p q : Nat)
    (h : p*((v.D^2*(8*v.J*(v.A^4-v.B^4)+16*v.A^4)*
      (v.J*(v.A^12-v.B^12)+2*v.A^12))*(v.A^v.E)^2) <
        q*((v.A^4-v.B^4)^4*(ParameterizedPairGrid.signal v)^2)) :
    ParameterizedPairGrid.normalized v p q := by
  unfold ParameterizedPairGrid.normalized
  rw [Nat.mul_comm 2 v.E,Nat.pow_mul]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

private theorem reorder (x y z : Nat) : x*y*z=x*z*y := by ac_rfl

/-- The full finite comparison reduces to small integer arithmetic after
the geometric cell telescope; the very large powers are never expanded. -/
theorem normalized : ParameterizedPairGrid.normalized data p q := by
  let W := GeometricOffsetSignal.cellWeight (B^2) (A^2) M
  let Vect := GeometricCellOrientation.oriented W (M+1)
  let T := 30*(A^2)^(5*(M+1))
  let C := 2*kept^2
  let P := A^G
  let S := ParameterizedPairGrid.signal data
  have bp : 0<B := by decide
  have ap : 0<A := by decide
  have tp : 0<T := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos ap))
  have endpointTail := transferred_tail B A M 10 z (by decide) (by decide) (by decide)
  have bounds := GeometricCellOrientation.lower (B^2) (A^2) M z
    (Nat.pow_le_pow_left (by decide : B≤A) 2) (by decide) endpointTail
  change F*T≤V*Vect at bounds
  have mass := FirstEllipticDiagonal.mass B J M G 2 radius kept bp room (by decide) radii
  dsimp only at mass
  rw [show B+1=A by decide] at mass
  change C*(B^6*P*(J-M-A)*Vect)^2≤(Y*T*S)^2 at mass
  have align : B^6*P*(J-M-A)=X*P := by
    change B^6*P*(J-M-A)=(B^6*(J-M-A))*P
    exact reorder (B^6) P (J-M-A)
  rw [align] at mass
  have angular := GeometricNormalizedSeparation.angular C (X*P) Y S V F T Vect tp mass bounds
  have final := GeometricNormalizedSeparation.normalized p q C R V F X Y cost P S
    (Nat.pow_pos ap) angular separation
  apply literal data p q
  dsimp only [data]
  exact final

/-- A cofinal unconditional rational rank-price improvement over 3/2,
for every genuine integer B3 row with distinct entries. -/
theorem cofinal (f : Nat → Nat) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃j,n<j ∧ p*(j+1)^3<q*f j :=
  ParameterizedPairGrid.cofinal data p q (by decide) (by decide) normalized f inj unique n

end Erdos41.FirstEllipticCubicPrice
#print axioms Erdos41.FirstEllipticCubicPrice.normalized
#print axioms Erdos41.FirstEllipticCubicPrice.cofinal
