module
prelude
public import GeometricPriceCeiling
public import ScaledSquareLedger
public import ChargedDiagonalLedger

@[expose] public section
namespace Erdos41.GeometricCeilingOffset
open ChargedDiagonalLedger FiniteOffsetDiagonals

def weight (A B E d : Nat) := B^(2*d)*A^(E-2*d)

private theorem p2 (x n : Nat) : (x^(6*n))^2=x^(12*n) := by
  rw [←Nat.pow_mul]; congr 1; omega

private theorem p6 (x n : Nat) : (x^(2*n))^6=x^(12*n) := by
  rw [←Nat.pow_mul]; congr 1; omega

theorem part (A B E d s x y D : Nat) (apos : 0<A) (room : 4*d+6*s≤E)
    (disk : x^2+y^2≤2*D^2) (safe : B^(12*s)*(A^(12*d)+B^(12*d))≤A^(12*(s+d))) :
    3*(x*(B^(4*d+6*s)*A^(E-(4*d+6*s)))+y*(B^(2*d+6*s)*A^(E-(2*d+6*s))))^2
      ≤8*D^2*(weight A B E d)^2 := by
  let u := B^(2*d)
  let v := A^(2*d)
  let g := A^(E-(4*d+6*s))
  have safety : (B^(6*s))^2*(v^6+u^6)≤(A^(6*s))^2*v^6 := by
    dsimp only [u,v]
    rw [p2,p2,p6,p6,←Nat.pow_add,←Nat.mul_add]
    exact safe
  have cmp := GeometricPriceCeiling.offset x y u v (B^(6*s)) (A^(6*s)) D
    (Nat.pow_pos apos) disk safety
  have first : B^(4*d+6*s)=u*u*B^(6*s) := by
    dsimp only [u]; rw [←Nat.pow_add,←Nat.pow_add]; congr 1; omega
  have second : B^(2*d+6*s)=u*B^(6*s) := by dsimp only [u]; rw [Nat.pow_add]
  have big : A^(E-(2*d+6*s))=v*g := by
    dsimp only [v,g]; rw [←Nat.pow_add]; congr 1; omega
  have wt : weight A B E d=(u*g)*(A^(6*s)*v) := by
    unfold weight
    dsimp only [u,g,v]
    rw [←Nat.pow_add,Nat.mul_assoc,←Nat.pow_add]
    congr 2
    omega
  rw [first,second,big,wt]
  change 3*(x*(u*u*B^(6*s)*g)+y*(u*B^(6*s)*(v*g)))^2≤_
  calc
    _ = (u*g)^2*(3*(B^(6*s)*(x*u+y*v))^2) := by grind
    _ ≤ (u*g)^2*(8*D^2*(A^(6*s)*v)^2) := Nat.mul_le_mul_left _ cmp
    _ = _ := by grind

/-- The full finite signal is at most the oriented geometric envelope,
including truncated endpoint cells and arbitrary rational directions. -/
theorem total (A B J M E D : Nat) (s : Nat → Nat) (c : Nat → Nat × Nat)
    (apos : 0<A) (room : ∀d≤M,4*d+6*s d≤E)
    (disk : ∀d≤M,(c d).1^2+(c d).2^2≤2*D^2)
    (safe : ∀d≤M,B^(12*s d)*(A^(12*d)+B^(12*d))≤A^(12*(s d+d))) :
    3*(diagonalSum A B J M E s c)^2 ≤
      8*D^2*(((List.range (M+1)).map (fun d => J*(orientations d*weight A B E d))).sum)^2 := by
  apply ScaledSquareLedger.accumulate
  intro d hd
  have dm : d≤M := by have h := List.mem_range.mp hd; omega
  let o := orientations d
  let n := J-d-s d
  let w := weight A B E d
  let z := (c d).1*(B^(4*d+6*s d)*A^(E-(4*d+6*s d)))+
    (c d).2*(B^(2*d+6*s d)*A^(E-(2*d+6*s d)))
  have one : 3*z^2≤8*D^2*w^2 := part A B E d (s d) _ _ D apos (room d dm) (disk d dm) (safe d dm)
  have ne : n≤J := by dsimp only [n]; omega
  change 3*(o*n*z)^2≤8*D^2*(J*(o*w))^2
  calc
    _ = (o*n)^2*(3*z^2) := by grind
    _ ≤ (o*n)^2*(8*D^2*w^2) := Nat.mul_le_mul_left _ one
    _ ≤ (o*J)^2*(8*D^2*w^2) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ne) 2)
    _ = _ := by grind

end Erdos41.GeometricCeilingOffset
#print axioms Erdos41.GeometricCeilingOffset.part
#print axioms Erdos41.GeometricCeilingOffset.total
