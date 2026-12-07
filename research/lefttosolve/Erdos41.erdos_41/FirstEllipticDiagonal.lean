module
prelude
public import GeometricCellOrientation
public import SquaredSignalLedger
public import ChargedDiagonalLedger

@[expose] public section
namespace Erdos41.FirstEllipticDiagonal
open MinimalGeometricShift GeometricRadialCoefficients GeometricOffsetSignal
open ChargedDiagonalLedger GeometricCellOrientation SignedCellSequence

def coeff (B j D d : Nat) := direction (B^(2*d)) ((B+1)^(2*d)) j D

private theorem part (B G j D d : Nat) (room : 6*shift B d+4*d≤G) :
    let A := B+1
    let s := shift B d
    let c := coeff B j D d
    geometricTerm B G j D d =
      c.1*(B^(4*d+6*s)*A^(G-(4*d+6*s)))+c.2*(B^(2*d+6*s)*A^(G-(2*d+6*s))) := by
  let A := B+1
  let s := shift B d
  let c := coeff B j D d
  let g := A^(G-(6*s+4*d))
  let u := B^(2*d)
  let v := A^(2*d)
  have first : B^(4*d+6*s)=u*u*B^(6*s) := by
    dsimp only [u]
    rw [←Nat.pow_add,←Nat.pow_add]
    congr 1
    omega
  have second : B^(2*d+6*s)=u*B^(6*s) := by dsimp only [u]; rw [Nat.pow_add]
  have small : A^(G-(4*d+6*s))=g := by rw [Nat.add_comm (4*d) (6*s)]
  have big : A^(G-(2*d+6*s))=v*g := by
    dsimp only [v,g]
    rw [←Nat.pow_add]
    congr 1
    dsimp only [s] at *
    omega
  change B^(6*s)*u*(c.1*u+c.2*v)*g =
    c.1*(B^(4*d+6*s)*A^(G-(4*d+6*s)))+c.2*(B^(2*d+6*s)*A^(G-(2*d+6*s)))
  rw [first,second,small,big]
  grind

private theorem range_mul (f : Nat → Nat) (k n : Nat) :
    ((List.range n).map (fun i => k*f i)).sum=k*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [ih,total,Nat.mul_add]

/-- Transfer every actual offset cell to the complete diagonal sum
used by the upstream finite packing certificate. -/
theorem mass (B J M G j D E : Nat) (bp : 0<B)
    (room : ∀d≤M,6*shift B d+4*d≤G) (dp : 2≤D)
    (retained : RefinedEllipticScalar.accuracy j*E^2 ≤
      (RefinedEllipticScalar.accuracy j-1)*(D-2)^2) :
    let A := B+1
    let W := cellWeight (B^2) (A^2) M
    let T := 30*(A^2)^(5*(M+1))
    let S := diagonalSum A B J M G (shift B) (coeff B j D)
    2*E^2*(B^6*A^G*(J-M-A)*oriented W (M+1))^2≤(A^6*T*S)^2 := by
  let A := B+1
  let a := B^2
  let b := A^2
  let W := cellWeight a b M
  let T := 30*b^(5*(M+1))
  let S := diagonalTerm A B J G (shift B) (coeff B j D)
  let K := B^6*A^G*(J-M-A)
  let Y := A^6*T
  let F := fun d => FiniteOffsetDiagonals.orientations d*W d
  have each (d : Nat) (dm : d≤M) : 2*E^2*(K*F d)^2 ≤ (Y*S d)^2 := by
    let o := FiniteOffsetDiagonals.orientations d
    let s := shift B d
    let Z := geometricTerm B G j D d
    have tail := bounded B d
    have count : J-M-A≤J-d-s := by dsimp only [s,A] at *; omega
    have one := GeometricOffsetSignal.lower B M G j D E d bp dm (room d dm) dp retained
    have normalize : 30*b^5*b^(5*M)=T := by
      dsimp only [T]
      rw [Nat.mul_assoc,←Nat.pow_add]
      congr 2
      omega
    change 2*E^2*(B^6*A^G*W d)^2≤(A^6*(30*b^5*b^(5*M))*Z)^2 at one
    rw [normalize] at one
    have upper : (J-M-A)*(A^6*T*Z)≤(J-d-s)*(A^6*T*Z) := Nat.mul_le_mul_right _ count
    have form : S d=o*(J-d-s)*Z := by
      change diagonalTerm A B J G (shift B) (coeff B j D) d=o*(J-d-s)*geometricTerm B G j D d
      rw [part B G j D d (room d dm)]
      rfl
    rw [form]
    change 2*E^2*(K*(o*W d))^2≤(Y*(o*(J-d-s)*Z))^2
    calc
      _ = (o*(J-M-A))^2*(2*E^2*(B^6*A^G*W d)^2) := by dsimp only [K]; grind
      _ ≤ (o*(J-M-A))^2*(A^6*T*Z)^2 := Nat.mul_le_mul_left _ one
      _ = (o*((J-M-A)*(A^6*T*Z)))^2 := by grind
      _ ≤ (o*((J-d-s)*(A^6*T*Z)))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left o upper) 2
      _ = _ := by dsimp only [Y]; grind
  have all := SquaredSignalLedger.accumulate (List.range (M+1)) (2*E^2)
    (fun d => Y*S d) (fun d => K*F d) (fun d hd => each d (by have t := List.mem_range.mp hd; omega))
  rw [range_mul,range_mul] at all
  have actual : total S (M+1)=diagonalSum A B J M G (shift B) (coeff B j D) := by
    change total S (M+1)=((List.range (M+1)).map S).sum
    have h := range_mul S 1 (M+1)
    simpa only [Nat.one_mul] using h.symm
  rw [actual] at all
  exact all

end Erdos41.FirstEllipticDiagonal
#print axioms Erdos41.FirstEllipticDiagonal.mass
