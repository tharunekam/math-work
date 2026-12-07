module
prelude
public import Init.Grind
public import Init.GrindInstances.Ring.Int
public import Init.Data.Int.Lemmas
public import Init.Omega

@[expose] public section
namespace Erdos41.AngularMomentSeparation

def sumGap (x y u v : Int) := x+y-u-v
def squareGap (x y u v : Int) := x^2+y^2-u^2-v^2

theorem identity (x y u v : Int) :
    squareGap x y u v=2*(x-u)*(x-v)+(y+u+v-x)*sumGap x y u v := by
  unfold squareGap sumGap
  grind

theorem exact (x y u v : Int) (same : x+y=u+v) :
    (squareGap x y u v).natAbs=2*(x-u).natAbs*(x-v).natAbs := by
  have h : sumGap x y u v=0 := by unfold sumGap; omega
  rw [identity,h,Int.mul_zero,Int.add_zero,Int.natAbs_mul,Int.natAbs_mul]
  rfl

/-- A genuine transverse comparison inside a physical window pays its
quadratic angular moment, up to the explicit three-radius window error. -/
theorem window (x y u v : Int) (R h : Nat)
    (x0 : 0≤x) (y0 : 0≤y) (u0 : 0≤u) (v0 : 0≤v)
    (xR : x≤R) (yR : y≤R) (uR : u≤R) (vR : v≤R)
    (near : (sumGap x y u v).natAbs≤h) :
    2*(x-u).natAbs*(x-v).natAbs≤(squareGap x y u v).natAbs+3*R*h := by
  let t := y+u+v-x
  have tlo : -(3*(R:Int))≤t := by dsimp only [t]; omega
  have thi : t≤3*(R:Int) := by dsimp only [t]; omega
  have tb : t.natAbs≤3*R := by omega
  have err : (t*sumGap x y u v).natAbs≤3*R*h := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul tb near
  have eqn : 2*(x-u)*(x-v) = squareGap x y u v+(-(t*sumGap x y u v)) := by
    rw [identity]
    change _=2*(x-u)*(x-v)+t*sumGap x y u v+(-(t*sumGap x y u v))
    omega
  have subs := Int.natAbs_add_le (squareGap x y u v) (-(t*sumGap x y u v))
  rw [←eqn,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul] at subs
  change 2*(x-u).natAbs*(x-v).natAbs≤_ at subs
  omega

theorem transverse (x y u v : Int) (R h d : Nat)
    (x0 : 0≤x) (y0 : 0≤y) (u0 : 0≤u) (v0 : 0≤v)
    (xR : x≤R) (yR : y≤R) (uR : u≤R) (vR : v≤R)
    (near : (sumGap x y u v).natAbs≤h)
    (away₁ : d≤(x-u).natAbs) (away₂ : d≤(x-v).natAbs) (fine : 3*R*h≤d^2) :
    d^2≤(squareGap x y u v).natAbs := by
  have pack := window x y u v R h x0 y0 u0 v0 xR yR uR vR near
  have both := Nat.mul_le_mul away₁ away₂
  rw [←Nat.pow_two] at both
  simp only [Nat.mul_assoc] at pack fine
  omega

end Erdos41.AngularMomentSeparation
#print axioms Erdos41.AngularMomentSeparation.identity
#print axioms Erdos41.AngularMomentSeparation.exact
#print axioms Erdos41.AngularMomentSeparation.window
#print axioms Erdos41.AngularMomentSeparation.transverse
