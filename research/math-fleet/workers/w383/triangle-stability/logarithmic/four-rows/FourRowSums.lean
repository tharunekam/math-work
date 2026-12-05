import FourRowCharge

namespace Rule30FourRows
open Rule30TriangleStability Rule30TriangleSum

def rowExcess (x : Nat → Int → Bool) (t : Nat) : Int :=
  5*(massRow x t:Int)-2*(2*(t:Int)+1)

private theorem sum_signed (f : Int → Bool) (a : Int) (n : Nat) :
    spanI (fun z=>signed (f z)) a n=5*(spanN (fun z=>FourStrip.white (f z)) a n:Int)-2*(n:Int) := by
  induction n with
  | zero => simp [spanN,spanI]
  | succ n ih =>
    simp only [spanN,spanI,Int.ofNat_add,signed]
    omega

private theorem subrow (x : Nat → Int → Bool) (t d e : Nat) (ed : e≤d) :
    spanI (fun z=>signed (x (t+d) z)) (-(t:Int)+(e:Int)) (2*t+1)≤rowExcess x (t+d)+4*(d:Int) := by
  let f:=fun z=>FourStrip.white (x (t+d) z)
  let b:=-((t+d:Nat):Int)
  let k:=d+e
  let n:=2*t+1
  have first:=nat_split f b k n
  have full:=nat_split f b (k+n) (d-e)
  rw [show k+n+(d-e)=2*(t+d)+1 by dsimp [k,n]; omega] at full
  rw [show b+(k:Int)= -(t:Int)+(e:Int) by dsimp [b,k]; omega] at first
  have inside : spanN f (-(t:Int)+(e:Int)) n≤massRow x (t+d) := by
    change spanN f (-(t:Int)+(e:Int)) n≤spanN f b (2*(t+d)+1)
    omega
  rw [sum_signed]
  change 5*(spanN f (-(t:Int)+(e:Int)) n:Int)-2*(n:Int)≤rowExcess x (t+d)+4*(d:Int)
  unfold rowExcess
  dsimp [n] at *
  omega

private theorem span_four (x : Nat → Int → Bool)
    (law : ∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) (a : Int) (n : Nat) :
    2*(spanN (rowBad (x t)) a n:Int)+(spatial (x t) a:Int) ≤
      4*spanI (fun z=>signed (x t z)) a n+
      5*spanI (fun z=>signed (x (t+1) z)) (a+1) n+
      3*spanI (fun z=>signed (x (t+2) z)) (a+2) n+
      2*spanI (fun z=>signed (x (t+3) z)) (a+2) n+(spatial (x t) (a+(n:Int)):Int) := by
  induction n with
  | zero => simp [spanN,spanI]
  | succ n ih =>
    have step:=four_charge x law t (a+(n:Int))
    simp only [spanN,spanI,Int.ofNat_add]
    rw [show a+((n+1:Nat):Int)=a+(n:Int)+1 by omega]
    rw [show a+1+(n:Int)=a+(n:Int)+1 by omega,
      show a+2+(n:Int)=a+(n:Int)+2 by omega]
    omega

theorem four_row_excess (x : Nat → Int → Bool)
    (law : ∀t z,x (t+1) z=FourStrip.rule (x t (z-1)) (x t z) (x t (z+1)))
    (t : Nat) : 2*(badRow x t:Int) ≤ 4*rowExcess x t+5*rowExcess x (t+1)+
      3*rowExcess x (t+2)+2*rowExcess x (t+3)+100 := by
  let a:= -(t:Int)
  let n:=2*t+1
  have bound:=span_four x law t a n
  change 2*(badRow x t:Int)+(spatial (x t) a:Int)≤_ at bound
  have s0:=subrow x t 0 0 (by decide)
  have s1:=subrow x t 1 1 (by decide)
  have s2:=subrow x t 2 2 (by decide)
  have s3:=subrow x t 3 2 (by decide)
  simp only [Nat.add_zero,Int.ofNat_zero,Int.add_zero,Int.mul_zero] at s0
  have cap' : spatial (x t) (a+(n:Int))≤32 := cap _ _ _ _ _ _
  dsimp [a,n] at bound cap'
  omega

end Rule30FourRows
#print axioms Rule30FourRows.four_row_excess
