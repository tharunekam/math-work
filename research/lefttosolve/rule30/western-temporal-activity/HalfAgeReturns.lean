prelude
import WhiteWallCount

namespace Rule30Midlife
open Rule30SharpFlipTransfer (Orbit Law)
open Rule30WhiteWallCount (count blocks)

/-- Across every site in the full spatial support of the singleton at age t,
at most 48 terminal black observations were white throughout its preceding
floor(t/2) ticks. The same count holds in this interval for every orbit. -/
theorem half_age (x : Orbit) (law : Law x) (t : Nat) :
    count x (t-t/2) (t/2) (-(t:Int)) (2*t+1)≤48 := by
  exact blocks x law (t-t/2) (t/2) 24 (2*t+1) (-(t:Int)) (by omega)

/-- The threshold extends to every fraction 1/m of the age, m≥1. -/
theorem fractional_age (x : Orbit) (law : Law x) (t m : Nat) (pos : 0<m) :
    count x (t-t/m) (t/m) (-(t:Int)) (2*t+1)≤24*m := by
  let h:=t/m
  let b:=h/6+1
  have step:h+1≤6*b:= by dsimp [b];omega
  have div_rem:=Nat.div_add_mod t m
  have rem:=Nat.mod_lt t pos
  have bound:=Nat.mul_le_mul_left m step
  have width : 2*t+1≤(12*m)*b := by
    rw [Nat.mul_assoc]
    rw [show m*(6*b)=6*(m*b) by rw [Nat.mul_left_comm]] at bound
    rw [Nat.mul_add,Nat.mul_one] at bound
    change m*h+t%m=t at div_rem
    omega
  have ans:=blocks x law (t-t/m) h (12*m) (2*t+1) (-(t:Int)) width
  change count x (t-t/m) h (-(t:Int)) (2*t+1)≤24*m
  omega

end Rule30Midlife
#print axioms Rule30Midlife.half_age
#print axioms Rule30Midlife.fractional_age
