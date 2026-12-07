module
prelude
public import SecondAngularMass
public import SecondAngularData
public import GeometricNormalizedSeparation
public import ParameterizedPairGrid

@[expose] public section
namespace Erdos41.SecondEllipticCubicPrice
open SecondAngularData

def G := 4*M+6*A


private theorem radii : RefinedEllipticScalar.accuracy 5*kept^2 ≤
    (RefinedEllipticScalar.accuracy 5-1)*(radius-2)^2 := by decide +kernel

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
  coeff := FirstEllipticDiagonal.coeff B 5 radius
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
    exact (GeometricRadialCoefficients.angle (B^(2*d)) (A^(2*d)) 5 radius kept
      (Nat.pow_le_pow_left (by decide : B≤A) _) (Nat.pow_pos (by decide : 0<A))
      (by decide) radii).1

private theorem literal (v : ParameterizedPairGrid.Data) (p q : Nat)
    (h : p*((v.D^2*(8*v.J*(v.A^4-v.B^4)+16*v.A^4)*
      (v.J*(v.A^12-v.B^12)+2*v.A^12))*(v.A^v.E)^2) <
        q*((v.A^4-v.B^4)^4*(ParameterizedPairGrid.signal v)^2)) :
    ParameterizedPairGrid.normalized v p q := by
  unfold ParameterizedPairGrid.normalized
  rw [Nat.mul_comm 2 v.E,Nat.pow_mul]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

private theorem reorder (x y z : Nat) : x*y*z=x*z*y := by ac_rfl

private theorem atA (A B J M G j D E : Nat) (aa : A=B+1) (bp : 0<B)
    (room : ∀d≤M,6*MinimalGeometricShift.shift B d+4*d≤G) (dp : 2≤D)
    (retained : RefinedEllipticScalar.accuracy j*E^2≤(RefinedEllipticScalar.accuracy j-1)*(D-2)^2) :
    2*E^2*((B^6*(J-M-A))*A^G*
      GeometricCellOrientation.oriented (SecondAngularOffset.weight (B^2) (A^2) M) (M+1))^2≤
    (A^6*(8*(A^2)^(9*M))*ChargedDiagonalLedger.diagonalSum A B J M G
      (MinimalGeometricShift.shift B) (FirstEllipticDiagonal.coeff B j D))^2 := by
  subst A
  have h := SecondAngularMass.mass B J M G j D E bp room dp retained
  dsimp only at h
  rw [reorder (B^6) ((B+1)^G) (J-M-(B+1))] at h
  exact h

private theorem allParameters (v : ParameterizedPairGrid.Data) (j E F p q : Nat)
    (aa : v.A=v.B+1)
    (s : v.shift=MinimalGeometricShift.shift v.B)
    (c : v.coeff=FirstEllipticDiagonal.coeff v.B j v.D)
    (room : ∀d≤v.M,6*MinimalGeometricShift.shift v.B d+4*d≤v.E)
    (dp : 2≤v.D)
    (retained : RefinedEllipticScalar.accuracy j*E^2≤(RefinedEllipticScalar.accuracy j-1)*(v.D-2)^2)
    (endpoint : F*(8*(v.A^2)^(9*v.M))≤8*GeometricCellOrientation.oriented
      (SecondAngularOffset.weight (v.B^2) (v.A^2) v.M) (v.M+1))
    (num : p*(v.D^2*(8*v.J*(v.A^4-v.B^4)+16*v.A^4)*
      (v.J*(v.A^12-v.B^12)+2*v.A^12))*(v.A^6*8)^2 <
      q*((v.A^4-v.B^4)^4)*(2*E^2*((v.B^6*(v.J-v.M-v.A))*F)^2)) :
    ParameterizedPairGrid.normalized v p q := by
  let T := 8*(v.A^2)^(9*v.M)
  let X := v.B^6*(v.J-v.M-v.A)
  let W := GeometricCellOrientation.oriented (SecondAngularOffset.weight (v.B^2) (v.A^2) v.M) (v.M+1)
  let price := v.D^2*(8*v.J*(v.A^4-v.B^4)+16*v.A^4)*(v.J*(v.A^12-v.B^12)+2*v.A^12)
  let S := ParameterizedPairGrid.signal v
  have actual : S=ChargedDiagonalLedger.diagonalSum v.A v.B v.J v.M v.E
      (MinimalGeometricShift.shift v.B) (FirstEllipticDiagonal.coeff v.B j v.D) := by
    change ChargedDiagonalLedger.diagonalSum _ _ _ _ _ v.shift v.coeff=_
    rw [s,c]
  have mass := atA v.A v.B v.J v.M v.E j v.D E aa v.positive room dp retained
  rw [←actual] at mass
  have ap := Nat.lt_of_lt_of_le v.positive v.ordered
  have tp : 0<T := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos ap))
  have angular := GeometricNormalizedSeparation.angular (2*E^2) (X*v.A^v.E) (v.A^6) S 8 F T W tp mass endpoint
  have final := GeometricNormalizedSeparation.normalized p q (2*E^2) ((v.A^4-v.B^4)^4)
    8 F X (v.A^6) price (v.A^v.E) S (Nat.pow_pos ap) angular num
  exact literal v p q final

private theorem moveEndpoint (v : ParameterizedPairGrid.Data) (a b m f : Nat)
    (va : v.A=a) (vb : v.B=b) (vm : v.M=m)
    (h : f*(8*(a^2)^(9*m))≤8*GeometricCellOrientation.oriented
      (SecondAngularOffset.weight (b^2) (a^2) m) (m+1)) :
    f*(8*(v.A^2)^(9*v.M))≤8*GeometricCellOrientation.oriented
      (SecondAngularOffset.weight (v.B^2) (v.A^2) v.M) (v.M+1) := by
  rw [va,vb,vm]
  exact h

/-- The five exact geometric moment bounds certify the second angular
polynomial without expanding the exponentially large physical grid. -/
theorem normalized : ParameterizedPairGrid.normalized data p q := by
  exact allParameters data 5 kept F p q (by decide) rfl rfl room (by decide) radii
    (moveEndpoint data A B M F rfl rfl rfl SecondAngularData.endpoints) SecondAngularData.separation

/-- An unconditional cofinal rank price strictly above 1.54424,
for every genuine integer B3 row with distinct entries. -/
theorem cofinal (f : Nat → Nat) (inj : ∀i j,f i=f j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (n : Nat) :
    ∃j,n<j ∧ p*(j+1)^3<q*f j :=
  ParameterizedPairGrid.cofinal data p q (by decide) (by decide) normalized f inj unique n

end Erdos41.SecondEllipticCubicPrice
#print axioms Erdos41.SecondEllipticCubicPrice.normalized
#print axioms Erdos41.SecondEllipticCubicPrice.cofinal
