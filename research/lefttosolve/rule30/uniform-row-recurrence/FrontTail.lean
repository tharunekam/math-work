prelude
import FrontExcision
import DoubleBoundary

namespace Rule30Leading
open Rule30PairSeparation (RuleLaw light_cone)
open Rule30AdaptiveRun (site)

/-- Count only the visible suffix of the protected leading-front strip. -/
theorem tail_transfer (f g:Nat→Bool) (e n:Nat) (agree:∀j,e≤j→f j=g j) :
    tally f n≤e+tally (fun j=>g (e+j)) (n-e) := by
  have small (a:Nat):tally f a≤a := by
    induction a with
    | zero=>exact Nat.le_refl _
    | succ a ih=>rw [tally];split <;> omega
  by_cases en:e≤n
  · have tail (t:Nat):tally f (e+t)≤e+tally (fun j=>g (e+j)) t := by
      induction t with
      | zero=>simpa [tally] using small e
      | succ t ih=>
        rw [Nat.add_succ,tally,tally,agree (e+t) (by omega)]
        split <;> omega
    simpa [show e+(n-e)=n by omega] using tail (n-e)
  · exact Nat.le_trans (small n) (by omega)

theorem tail_census (x : Nat → Int → Bool) (law : RuleLaw x)
    (a h s e : Nat) (d : Int) (black : x a d=true)
    (blank : ∀z : Int, d-2*(h:Int)+(e:Int)≤z → z<d → x a z=false)
    (age : (s*(2*(2^s+1))+4)*(4*2^s)≤h) :
    s≤e+tally (fun j:Nat=>x (a+h) (d-(h:Int)+((e+j:Nat):Int))) (s*(2*(2^s+1))+2-e) := by
  let b:=fun z : Int=>if z<0 then false else x a (d+z)
  let y:=Rule30DoubleBoundary.evolution b
  have uy : RuleLaw y := fun _ _=>rfl
  have sy : Leading y := by
    constructor
    · change (if (0:Int)<0 then false else x a (d+0))=true
      simpa using black
    · intro z hz
      change (if z<0 then false else x a (d+z))=false
      simp [hz]
  have inc:=census y sy uy h s age
  let f:=fun j : Nat=>site y (j+2) h
  let g:=fun j : Nat=>x (a+h) (d-(h:Int)+(j:Int))
  have shifted:RuleLaw (fun t z=>x (a+t) (d+z)) := by
    intro t z
    change x (a+(t+1)) (d+z)=_
    rw [Nat.add_succ,law,show d+z-1=d+(z-1) by omega,show d+z+1=d+(z+1) by omega]
  have eq (j : Nat) (ej : e≤j) : f j=g j := by
    have inputs (z : Int) (lo : (e:Int)-2*(h:Int)≤z) (_ : z≤(j:Int)) :
        (fun t z=>x (a+t) (d+z)) 0 z=y 0 z := by
      change x (a+0) (d+z)=(if z<0 then false else x a (d+z))
      by_cases neg : z<0
      · simpa [neg] using blank (d+z) (by omega) (by omega)
      · simp [neg]
    have same:=light_cone ((fun t z=>x (a+t) (d+z))) y shifted uy 0
      ((e:Int)-2*(h:Int)) (j:Int) inputs h ((j:Int)-(h:Int)) (by omega) (by omega)
    change y h (((j+2:Nat):Int)-2-(h:Int))=x (a+h) (d-(h:Int)+(j:Int))
    change x (a+(0+h)) (d+((j:Int)-(h:Int)))=y h ((j:Int)-(h:Int)) at same
    rw [show ((j+2:Nat):Int)-2-(h:Int)=(j:Int)-(h:Int) by omega,
      show d-(h:Int)+(j:Int)=d+((j:Int)-(h:Int)) by omega]
    simpa using same.symm
  exact Nat.le_trans inc (tail_transfer f g e _ eq)


end Rule30Leading
#print axioms Rule30Leading.tail_transfer
#print axioms Rule30Leading.tail_census
