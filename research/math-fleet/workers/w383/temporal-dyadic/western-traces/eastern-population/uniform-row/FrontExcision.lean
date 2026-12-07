prelude
import LeadingCensus

namespace Rule30Leading
open Rule30PairSeparation (RuleLaw light_cone)
open Rule30AdaptiveRun (site)

private def evolve (f : Int → Bool) : Nat → Int → Bool
  | 0 => f
  | t+1 => fun z=>evolve f t (z-1) ^^ (evolve f t z || evolve f t (z+1))

private def view (x : Nat → Int → Bool) (a : Nat) (d : Int) (t : Nat) (z : Int) :=
  x (a+t) (d+z)

private theorem view_law (x : Nat → Int → Bool) (law : RuleLaw x) (a : Nat) (d : Int) :
    RuleLaw (view x a d) := by
  intro t z
  unfold view
  rw [Nat.add_succ,law,show d+z-1=d+(z-1) by omega,show d+z+1=d+(z+1) by omega]

private theorem tally_le (f : Nat → Bool) (n : Nat) : tally f n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [tally];split <;> omega

private theorem transfer_tally (f g : Nat → Bool) (e n : Nat)
    (agree : ∀j, e≤j → f j=g j) : tally f n≤e+tally g n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    by_cases he : e≤n
    · rw [tally,tally,agree n he]
      split <;> omega
    · have enough:=tally_le f (n+1)
      omega

/-- A long initial empty interval immediately west of d guarantees a
quantitative population at age h in the next H sites from d-h. Arbitrary
occupied sites to the west can affect only the first e terms of this census. -/
theorem excised_census (x : Nat → Int → Bool) (law : RuleLaw x)
    (a h s e : Nat) (d : Int) (black : x a d=true)
    (blank : ∀z : Int, d-2*(h:Int)+(e:Int)≤z → z<d → x a z=false)
    (age : (s*(2*(2^s+1))+4)*(4*2^s)≤h) :
    s≤e+tally (fun j:Nat=>x (a+h) (d-(h:Int)+(j:Int))) (s*(2*(2^s+1))+2) := by
  let b:=fun z : Int=>if z<0 then false else x a (d+z)
  let y:=evolve b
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
  have eq (j : Nat) (ej : e≤j) : f j=g j := by
    have inputs (z : Int) (lo : (e:Int)-2*(h:Int)≤z) (_ : z≤(j:Int)) :
        view x a d 0 z=y 0 z := by
      change x (a+0) (d+z)=(if z<0 then false else x a (d+z))
      by_cases neg : z<0
      · simpa [neg] using blank (d+z) (by omega) (by omega)
      · simp [neg]
    have same:=light_cone (view x a d) y (view_law x law a d) uy 0
      ((e:Int)-2*(h:Int)) (j:Int) inputs h ((j:Int)-(h:Int)) (by omega) (by omega)
    change y h (((j+2:Nat):Int)-2-(h:Int))=x (a+h) (d-(h:Int)+(j:Int))
    change x (a+(0+h)) (d+((j:Int)-(h:Int)))=y h ((j:Int)-(h:Int)) at same
    rw [show ((j+2:Nat):Int)-2-(h:Int)=(j:Int)-(h:Int) by omega,
      show d-(h:Int)+(j:Int)=d+((j:Int)-(h:Int)) by omega]
    simpa using same.symm
  exact Nat.le_trans inc (transfer_tally f g e _ eq)

end Rule30Leading
#print axioms Rule30Leading.excised_census
