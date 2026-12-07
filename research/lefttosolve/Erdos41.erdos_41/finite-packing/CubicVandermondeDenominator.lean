module
prelude
public import CubicImageLedger
public import Init.Data.Int.DivMod.Lemmas

@[expose] public section
namespace Erdos41.CubicVandermondeDenominator
open CubicImageLedger

private theorem times {q x : Int} (hx : q∣x) (r : Int) : q∣x*r := by
  obtain ⟨t,eq⟩ := hx
  exact ⟨t*r,by rw [eq,Int.mul_assoc]⟩

private theorem diff {q x y : Int} (hx : q∣x) (hy : q∣y) : q∣x-y := by
  obtain ⟨t,ex⟩ := hx
  obtain ⟨s,ey⟩ := hy
  exact ⟨t-s,by rw [ex,ey,Int.mul_sub]⟩

private theorem plus {q x y : Int} (hx : q∣x) (hy : q∣y) : q∣x+y := by
  obtain ⟨t,ex⟩ := hx
  obtain ⟨s,ey⟩ := hy
  exact ⟨t+s,by rw [ex,ey,Int.mul_add]⟩

def det (x y z : Int) := x*y*z*(y-x)*(z-x)*(z-y)

/-- If q divides all four numerator values, it divides the four integer
coefficients after multiplication by the exact Vandermonde determinant. -/
theorem coefficients (q a b c d x y z : Int) (d0 : q∣value a b c d 0)
    (dx : q∣value a b c d x) (dy : q∣value a b c d y) (dz : q∣value a b c d z) :
    q∣det x y z*a ∧ q∣det x y z*b ∧ q∣det x y z*c ∧ q∣det x y z*d := by
  let A := x*y*z
  let B := A*(y-x)*(z-x)
  let V := B*(z-y)
  let F := fun t : Int => a*t^2+b*t+c
  let G := fun t : Int => a*(x+t)+b
  have base (t:Int) (fine : q∣value a b c d t) : q∣t*F t := by
    have e : t*F t=value a b c d t-value a b c d 0 := by dsimp [F,value]; grind
    rw [e]; exact diff fine d0
  have fx : q∣A*F x := by
    have e : A*F x=(x*F x)*(y*z) := by dsimp [A]; grind
    rw [e]; exact times (base x dx) _
  have fy : q∣A*F y := by
    have e : A*F y=(y*F y)*(x*z) := by dsimp [A]; grind
    rw [e]; exact times (base y dy) _
  have fz : q∣A*F z := by
    have e : A*F z=(z*F z)*(x*y) := by dsimp [A]; grind
    rw [e]; exact times (base z dz) _
  have step (t:Int) (fine : q∣A*F t) : q∣A*(t-x)*G t := by
    have e : A*(t-x)*G t=A*F t-A*F x := by dsimp [G,F]; grind
    rw [e]; exact diff fine fx
  have gy : q∣B*G y := by
    have e : B*G y=(A*(y-x)*G y)*(z-x) := by dsimp [B]; grind
    rw [e]; exact times (step y fy) _
  have gz : q∣B*G z := by
    have e : B*G z=(A*(z-x)*G z)*(y-x) := by dsimp [B]; grind
    rw [e]; exact times (step z fz) _
  have va : q∣V*a := by
    have e : V*a=B*G z-B*G y := by dsimp [V,G]; grind
    rw [e]; exact diff gz gy
  have vb : q∣V*b := by
    have e : V*b=(B*G y)*(z-y)-(V*a)*(x+y) := by dsimp [V,G]; grind
    rw [e]; exact diff (times gy _) (times va _)
  have vc : q∣V*c := by
    have e : V*c=(A*F x)*((y-x)*(z-x)*(z-y))-(V*a)*x^2-(V*b)*x := by dsimp [V,B,F]; grind
    rw [e]; exact diff (diff (times fx _) (times va _)) (times vb _)
  have vd : q∣V*d := by
    have e : V*d=value a b c d 0*V := by unfold value; grind
    rw [e]; exact times d0 _
  exact ⟨va,vb,vc,vd⟩

/-- For a reduced rational coefficient vector, four integral point values
clear its common denominator with the six pairwise input differences. -/
theorem denominator (q a b c d x y z k l m n t : Int)
    (reduced : k*a+l*b+m*c+n*d+t*q=1) (d0 : q∣value a b c d 0)
    (dx : q∣value a b c d x) (dy : q∣value a b c d y) (dz : q∣value a b c d z) :
    q∣det x y z := by
  obtain ⟨ha,hb,hc,hd⟩ := coefficients q a b c d x y z d0 dx dy dz
  let V := det x y z
  have hq : q∣(V*t)*q := ⟨V*t,by grind⟩
  have total := plus (plus (plus (plus (times ha k) (times hb l)) (times hc m)) (times hd n)) hq
  have e : (V*a)*k+(V*b)*l+(V*c)*m+(V*d)*n+(V*t)*q=V := calc
    _ = V*(k*a+l*b+m*c+n*d+t*q) := by grind
    _ = V := by rw [reduced,Int.mul_one]
  change q∣(V*a)*k+(V*b)*l+(V*c)*m+(V*d)*n+(V*t)*q at total
  rw [e] at total; exact total

end Erdos41.CubicVandermondeDenominator
#print axioms Erdos41.CubicVandermondeDenominator.coefficients
#print axioms Erdos41.CubicVandermondeDenominator.denominator
