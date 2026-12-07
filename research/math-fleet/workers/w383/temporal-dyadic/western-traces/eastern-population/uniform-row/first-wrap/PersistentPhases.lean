prelude
import RightFrontCriterion
import AdjacentDelay
import PhaseHalving

namespace Rule30FirstWrap
open Rule30PairSeparation (RuleLaw)

private theorem same_of_xor {a b c:Bool} (h:(a ^^ b)=(b ^^ c)) : a=c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem integrate_twice (f d:Nat→Bool) (p:Nat)
    (tick:∀t,f (t+1)=(f t ^^ d t)) (period:∀t,d (t+p)=d t) (t:Nat) :
    f (t+(p+p))=f t := by
  have a:=Rule30WrapPhase.lag_constant f d p tick period t
  have b:=Rule30WrapPhase.lag_constant f d p tick period (t+p)
  rw [show t+(p+p)=(t+p)+p by omega]
  exact same_of_xor (b.trans a.symm)

/-- A uniform dyadic period for a finite prefix of the actual right front. -/
theorem front_prefix_period (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (k:Nat) :
    ∀j:Int,j≤(k:Int)→∀t:Nat,front x j (t+2^k)=front x j t := by
  induction k with
  | zero=>
    intro j hj t
    by_cases iszero:j=0
    · rw [iszero,outer x ux seed,outer x ux seed]
    · have vacuum (a:Nat) : front x j a=false := by
        have empty:=Rule30FirstArrival.empty_cone x ux 0 a ((a:Int)-j)
          (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
        simpa only [front,Nat.zero_add] using empty
      rw [vacuum,vacuum]
  | succ k ih=>
    intro j hj t
    have powers:2^(k+1)=2^k+2^k:=by rw [Nat.pow_succ];omega
    rw [powers]
    by_cases prev:j≤(k:Int)
    · rw [show t+(2^k+2^k)=(t+2^k)+2^k by omega,ih j prev,ih j prev]
    · exact integrate_twice (front x j) (fun a=>front x (j-1) a || front x (j-2) a)
        (2^k) (front_tick x ux j)
        (fun a=>by rw [ih (j-1) (by omega),ih (j-2) (by omega)]) t

private theorem period_mul (f:Nat→Bool) (p:Nat) (period:∀t,f (t+p)=f t) (c t:Nat) :
    f (t+c*p)=f t := by
  induction c with
  | zero=>simp
  | succ c ih=>rw [Nat.succ_mul,←Nat.add_assoc,period,ih]

/-- Every finite collection of odd-column tests has the two genuine
surviving dyadic phases zero and four. -/
theorem persistent_phases (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (k c a i:Nat)
    (base:a=0 ∨ a=4) (within:i≤k) :
    front x ((2*i+1:Nat):Int) (a+c*2^(2*k+1)+i)=false := by
  rw [show a+c*2^(2*k+1)+i=(a+i)+c*2^(2*k+1) by omega,
    period_mul (front x ((2*i+1:Nat):Int)) (2^(2*k+1))
      (front_prefix_period x ux seed (2*k+1) _ (by omega)) c (a+i)]
  rcases base with h|h
  · subst a
    have empty:=Rule30FirstArrival.empty_cone x ux 0 i ((i:Int)-((2*i+1:Nat):Int))
      (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
    simpa only [front,Nat.zero_add] using empty
  · subst a
    have h:=seventh_white x ux seed (4+i)
    change x (4+i) (7-((4+i:Nat):Int))=false at h
    simpa only [front,show ((4+i:Nat):Int)-((2*i+1:Nat):Int)=7-((4+i:Nat):Int) by omega] using h

/-- Actual left-front columns can stay white for arbitrarily many ticks
after their light cone first touches the seed. -/
theorem long_initial_white (x:Nat→Int→Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (k c a m:Nat)
    (base:a=0 ∨ a=4) (phase:m=a+c*2^(2*k+1)) (t:Nat) (time:t≤m+k) :
    west x (((2*m:Nat):Int)-1) t=false := by
  by_cases early:t<m
  · have h:=Rule30FirstArrival.empty_cone x ux 0 t (((2*m:Nat):Int)-1-(t:Int))
      (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
    simpa only [west,Nat.zero_add] using h
  · let i:=t-m
    have test:=persistent_phases x ux seed k c a i base (by dsimp [i];omega)
    rw [←phase,show m+i=t by dsimp [i];omega] at test
    simpa only [west,front,show (t:Int)-((2*i+1:Nat):Int)=((2*m:Nat):Int)-1-(t:Int) by dsimp [i];omega] using test

end Rule30FirstWrap
#print axioms Rule30FirstWrap.front_prefix_period
#print axioms Rule30FirstWrap.persistent_phases
#print axioms Rule30FirstWrap.long_initial_white
