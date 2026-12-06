import FinitePulse

namespace Rule30VacuumGap
open Rule30PairSeparation

def evolution (row : Int→Bool) : Nat→Int→Bool
  | 0=>row
  | t+1=>fun z=>evolution row t (z-1) ^^ (evolution row t z || evolution row t (z+1))

theorem evolution_law (row : Int→Bool) : RuleLaw (evolution row) := fun _ _=>rfl

theorem right_cone (x y : Nat→Int→Bool) (xl : RuleLaw x) (yl : RuleLaw y)
    (k : Int) (start : ∀z, k≤z → x 0 z=y 0 z)
    (t : Nat) (z : Int) (large : k+(t:Int)≤z) : x t z=y t z := by
  induction t generalizing z with
  | zero => exact start z (by omega)
  | succ t ih => rw [xl,yl,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]

/-- Uniformly over every bi-infinite configuration that dies at t, any
spatial white block followed by black is shorter than 2t by a logarithmic
additive term. The row need not itself have finite support. -/
theorem vacuum_gap (x : Nat→Int→Bool) (law : RuleLaw x) (t s g : Nat) (pin : Int)
    (alive : x 0 pin=true)
    (gap : ∀z, pin-(g:Int)≤z → z<pin → x 0 z=false)
    (dead : ∀z, x t z=false) (hs : 0<s) (age : 2^(2*s+7)≤t) :
    g+5*s+1≤2*t := by
  let row:=fun z : Int=>if z<0 then false else x 0 (pin+z)
  let y:=evolution row
  let translated:=fun b : Nat=>fun z : Int=>x b (pin+z)
  have seed : leftSeed y := by
    constructor
    · simpa [y,evolution,row] using alive
    · intro z neg
      simp [y,evolution,row,neg]
  have yl : RuleLaw y := evolution_law row
  have shifted : RuleLaw translated := by
    intro a z
    change x (a+1) (pin+z)=_
    rw [law]
    change (x a (pin+z-1) ^^ (x a (pin+z) || x a (pin+z+1)))=
      (x a (pin+(z-1)) ^^ (x a (pin+z) || x a (pin+(z+1))))
    rw [show pin+z-1=pin+(z-1) by omega,show pin+z+1=pin+(z+1) by omega]
  have initial (z : Int) (near : -(g:Int)≤z) : y 0 z=translated 0 z := by
    change (if z<0 then false else x 0 (pin+z))=x 0 (pin+z)
    split
    · symm
      apply gap <;> omega
    · rfl
  obtain ⟨j,lo,on⟩:=beyond_log y seed yl t s hs age
  apply Classical.byContradiction
  intro weak
  have equal:=right_cone y translated yl shifted (-(g:Int)) initial t ((j:Int)-(t:Int)) (by omega)
  have off : translated t ((j:Int)-(t:Int))=false := dead _
  rw [on,off] at equal
  cases equal

end Rule30VacuumGap
#print axioms Rule30VacuumGap.right_cone
#print axioms Rule30VacuumGap.vacuum_gap
