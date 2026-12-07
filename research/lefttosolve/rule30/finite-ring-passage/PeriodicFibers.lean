prelude
import FiniteWhiteFiber

namespace Rule30PeriodicFibers
open Rule30PairSeparation (RuleLaw)
open Rule30WhiteProfile (FrontState pattern)

/-- On an odd-period row with a first eastern black, no white run at
the distinguished site can last longer than one circuit. -/
theorem odd_run_ends (x:Nat→Int→Bool) (law:RuleLaw x) (a n d:Nat)
    (odd:n%2=1) (dp:0<d) (dn:d<n)
    (front:FrontState (fun i:Nat=>x a (i:Int)) d)
    (wrap:x a (-(n:Int))=x a 0) :
    ¬∀t:Nat,t<n+1→x (a+t) 0=false := by
  intro run
  have west:=(Rule30WhiteFiber.white_iff x law a d (n+1) dp front).mp run n (by omega)
  have off:=front.1 0 dp
  change x a 0=false at off
  simp [wrap,off,pattern,odd,show n≠d by omega] at west
  omega

/-- For even n, an entire period matching the d=1 spatial template
forces the fixed checkerboard on the complete western half-line, so the
marked site stays white at all future times. -/
theorem even_run_forever (x:Nat→Int→Bool) (law:RuleLaw x) (a n:Nat)
    (np:0<n) (even:n%2=0) (front:FrontState (fun i:Nat=>x a (i:Int)) 1)
    (wrap:∀i:Nat,x a (-((i+n:Nat):Int))=x a (-(i:Int)))
    (run:∀t:Nat,t<n→x (a+t) 0=false) : ∀t:Nat,x (a+t) 0=false := by
  have shape (i:Nat) : pattern 1 (i+1)=decide (i%2=1) := by
    have iff_ : (i=1 ∨ (1<i ∧ i%2=1)) ↔ i%2=1 := by omega
    simp [pattern,iff_]
  have old:=(Rule30WhiteFiber.white_iff x law a 1 n (by omega) front).mp run
  have full (i:Nat) : x a (-(i:Int))=pattern 1 (i+1) := by
    induction i using Nat.strongRecOn with
    | _ i ih =>
      by_cases small:i<n
      · exact old i small
      · have h:=ih (i-n) (by omega)
        have e:=wrap (i-n)
        rw [show i-n+n=i by omega] at e
        rw [e,h,shape,shape,show (i-n)%2=i%2 by omega]
  intro t
  exact (Rule30WhiteFiber.white_iff x law a 1 (t+1) (by omega) front).mpr
    (fun i _=>full i) t (by omega)

end Rule30PeriodicFibers
#print axioms Rule30PeriodicFibers.odd_run_ends
#print axioms Rule30PeriodicFibers.even_run_forever
