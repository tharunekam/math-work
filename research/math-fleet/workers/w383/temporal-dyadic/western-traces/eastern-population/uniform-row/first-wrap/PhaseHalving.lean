prelude
import Init.Omega

namespace Rule30WrapPhase
def weight (b:Bool) : Nat := if b then 1 else 0
def total (v:Nat→Nat) : Nat→Nat
  | 0=>0
  | n+1=>total v n+v n

private theorem combine (f g:Nat→Nat) (n:Nat) :
    total f n+total g n=total (fun i=>f i+g i) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [total];omega

private theorem split (v:Nat→Nat) (n m:Nat) :
    total v (n+m)=total v n+total (fun i=>v (n+i)) m := by
  induction m with
  | zero=>simp [total]
  | succ m ih=>rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

/-- For a new odd record each previous phase has two lifts, and exactly one
of them passes the next zero-bit test whenever the previous phase passed. -/
theorem paired_count (p i:Nat) (old test:Nat→Bool)
    (repeat:∀t,old (t+p)=old t) (flip:∀t,test (t+p)= !test t) :
    total (fun t=>weight (old t && !test (t+i))) (p+p)=total (fun t=>weight (old t)) p := by
  let v:=fun t=>weight (old t && !test (t+i))
  change total v (p+p)=total _ p
  rw [split,combine]
  have eq:(fun t=>v t+v (p+t))=(fun t=>weight (old t)) := by
    funext t
    dsimp [v]
    rw [show p+t=t+p by omega,repeat,show t+p+i=(t+i)+p by omega,flip]
    cases old t <;> cases test (t+i) <;> rfl
  rw [eq]

/-- A periodic Boolean driver makes the one-column return bit independent
of phase. A nonzero value gives the complemented period used by paired_count. -/
theorem lag_constant (f drive:Nat→Bool) (p:Nat)
    (step:∀t,f (t+1)=f t ^^ drive t) (period:∀t,drive (t+p)=drive t) (t:Nat) :
    (f (t+p) ^^ f t)=(f p ^^ f 0) := by
  induction t with
  | zero=>simp
  | succ t ih=>
    rw [show t+1+p=(t+p)+1 by omega,step (t+p),step t,period]
    cases a:f (t+p) <;> cases b:f t <;> cases drive t <;> simp [a,b] at ih ⊢ <;> exact ih

end Rule30WrapPhase
#print axioms Rule30WrapPhase.paired_count
#print axioms Rule30WrapPhase.lag_constant
