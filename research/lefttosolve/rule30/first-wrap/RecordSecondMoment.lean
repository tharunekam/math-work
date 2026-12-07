prelude
import SingletonPhaseCoordinates

namespace Rule30RecordMoment
open Rule30PairSeparation (RuleLaw)
open Rule30SingletonPhase (signedRecord)

def sumN (f:Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumN f n+f n

def running (f:Nat → Nat → Int) (r t:Nat) : Int := sumN (fun j=>f j t) r

def meanNumerator (f:Nat → Nat → Int) (r:Nat) : Int :=
  sumN (fun t=>running f r t*running f r t) (2^r)

private theorem double_pow (r : Nat) : 2^(r+1)=2^r+2^r := by rw [Nat.pow_succ];omega

private theorem cut (f:Nat → Int) (k n:Nat) :
    sumN f (k+n)=sumN f k+sumN (fun t=>f (k+t)) n := by
  induction n with
  | zero=>simp [sumN]
  | succ n ih=>rw [Nat.add_succ,sumN,ih,sumN,Int.add_assoc]

private theorem add_sums (f g:Nat → Int) (n:Nat) :
    sumN f n+sumN g n=sumN (fun t=>f t+g t) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [sumN];omega

private theorem const_two (n:Nat) : sumN (fun _=>2) n=2*(n:Int) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sumN,ih];omega

private theorem sum_le (f g:Nat → Int) (point:∀t,f t≤g t) (n:Nat) : sumN f n≤sumN g n := by
  induction n with
  | zero=>exact Int.le_refl _
  | succ n ih=>exact Int.add_le_add ih (point n)

private theorem doubled (f:Nat→Int) (n:Nat) :
    sumN (fun t=>2*f t+2) n=2*sumN f n+2*(n:Int) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sumN,ih,sumN];omega

private theorem square_pair (a b:Int) : (a+b)*(a+b)+(a+(-b))*(a+(-b))=2*(a*a)+2*(b*b) := by
  simp only [Int.add_mul,Int.mul_add,Int.neg_mul,Int.mul_neg];omega

theorem running_period (f:Nat → Nat → Int) (anti:∀r t,f r (t+2^r)= -f r t) (r t:Nat) :
    running f r (t+2^r)=running f r t := by
  induction r generalizing t with
  | zero=>rfl
  | succ r ih=>
    rw [double_pow,show t+(2^r+2^r)=(t+2^r)+2^r by omega]
    change running f r ((t+2^r)+2^r)+f r ((t+2^r)+2^r)=running f r t+f r t
    rw [ih,ih,anti,anti,Int.neg_neg]

theorem second_moment (f:Nat → Nat → Int) (anti:∀r t,f r (t+2^r)= -f r t)
    (unitBound:∀r t,f r t*f r t≤1) (r:Nat) :
    meanNumerator f r≤(r:Int)*((2^r:Nat):Int) := by
  induction r with
  | zero=>change (0:Int)≤0;exact Int.le_refl _
  | succ r ih=>
    let p:=2^r
    change sumN (fun t=>running f (r+1) t*running f (r+1) t) (2^(r+1))≤_
    rw [double_pow,cut,add_sums]
    have point (t:Nat) :
        running f (r+1) t*running f (r+1) t+
        running f (r+1) (p+t)*running f (r+1) (p+t)≤2*(running f r t*running f r t)+2 := by
      change (running f r t+f r t)*(running f r t+f r t)+
        (running f r (p+t)+f r (p+t))*(running f r (p+t)+f r (p+t))≤_
      rw [show p+t=t+2^r by dsimp [p];omega,running_period f anti r t,anti r t,square_pair]
      have bound:=unitBound r t
      omega
    have estimate:=sum_le _ _ point p
    rw [doubled] at estimate
    change sumN _ p≤_
    change sumN (fun t=>running f r t*running f r t) p≤(r:Int)*(p:Int) at ih
    have expr:((r+1:Nat):Int)*((p+p:Nat):Int)=2*((r:Int)*(p:Int))+2*(p:Int) := by
      simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.mul_add,Int.one_mul];omega
    change sumN _ p≤((r+1:Nat):Int)*((p+p:Nat):Int)
    rw [expr]
    exact Int.le_trans estimate (by omega)

/-- The mean square of the first r signed even-record gates on the singleton orbit is at most r.
Their normalized average therefore has mean square at most 1/r when r is positive. -/
theorem singleton_second_moment (x:Nat → Int → Bool) (ux:RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (r:Nat) :
    meanNumerator (signedRecord x) r≤(r:Int)*((2^r:Nat):Int) :=
  second_moment _ (Rule30SingletonPhase.signedRecord_anti x ux seed)
    (Rule30SingletonPhase.signedRecord_square_le_one x) r

end Rule30RecordMoment
#print axioms Rule30RecordMoment.running_period
#print axioms Rule30RecordMoment.second_moment
#print axioms Rule30RecordMoment.singleton_second_moment
