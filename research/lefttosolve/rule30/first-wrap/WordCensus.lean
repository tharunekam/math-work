prelude
import PhaseBijection
import PhaseHalving

namespace Rule30WordCensus
open Rule30FrontSampling (Word)
open Rule30RecordSampling (Complements readings)
open Rule30WrapPhase (total)

def cube : (r : Nat) → (Word r → Nat) → Nat
  | 0,f => f ()
  | r+1,f => cube r (fun w=>f (w,false)+f (w,true))

private theorem split_sum (f : Nat→Nat) (p n : Nat) :
    total f (p+n)=total f p+total (fun t=>f (p+t)) n := by
  induction n with
  | zero=>simp [total]
  | succ n ih=>rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

private theorem add_sum (f g : Nat → Nat) (n : Nat) :
    total f n+total g n=total (fun i=>f i+g i) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [total];omega

/-- Integrate any natural-valued observable of all sampled record coordinates over a whole period. -/
theorem uniform (bit : Nat→Nat→Bool) (law : Complements bit) (r : Nat) (f : Word r→Nat) :
    total (fun t=>f (readings bit r t)) (2^r)=cube r f := by
  induction r with
  | zero=>simp [total,readings,cube]
  | succ r ih=>
    have two:2^(r+1)=2^r+2^r:=by rw [Nat.pow_succ];omega
    rw [two,split_sum,add_sum,cube]
    refine (congrArg (fun g=>total g (2^r)) ?_).trans (ih (fun w=>f (w,false)+f (w,true)))
    funext t
    rw [Nat.add_comm (2^r) t]
    change f (readings bit r t,bit r t)+f (readings bit r (t+2^r),bit r (t+2^r))=
      f (readings bit r t,false)+f (readings bit r t,true)
    rw [Rule30RecordSampling.repeat_readings bit law,law r t]
    cases bit r t
    · rfl
    · exact Nat.add_comm _ _

private theorem cube_times (r : Nat) (f : Word r→Nat) (c : Nat) :
    cube r (fun w=>f w*c)=cube r f*c := by
  induction r with
  | zero=>rfl
  | succ r ih=>
    simp only [cube,←Nat.add_mul]
    exact ih _

def blockProd (g : Nat→Bool→Bool→Nat) : (r : Nat) → Word (2*r) → Nat
  | 0,_=>1
  | r+1,((w,a),b)=>blockProd g r w*g r a b

def cap (g : Nat→Bool→Bool→Nat) (r : Nat) : Nat :=
  (g r false false+g r false true)+(g r true false+g r true true)

def capacity (g : Nat→Bool→Bool→Nat) : Nat→Nat
  | 0=>1
  | r+1=>capacity g r*cap g r

theorem product (g : Nat→Bool→Bool→Nat) (r : Nat) :
    cube (2*r) (blockProd g r)=capacity g r := by
  induction r with
  | zero=>rfl
  | succ r ih=>
    change cube (2*r) (fun w=>
      (blockProd g r w*g r false false+blockProd g r w*g r false true)+
      (blockProd g r w*g r true false+blockProd g r w*g r true true))=capacity g r*cap g r
    simp only [←Nat.mul_add]
    exact (cube_times (2*r) (blockProd g r) (cap g r)).trans (congrArg (fun n=>n*cap g r) ih)

/-- Pairwise restrictions on successive independent binary coordinates have a product census. -/
theorem block_census (bit : Nat→Nat→Bool) (law : Complements bit) (g : Nat→Bool→Bool→Nat) (r : Nat) :
    total (fun t=>blockProd g r (readings bit (2*r) t)) (2^(2*r))=capacity g r :=
  (uniform bit law (2*r) _).trans (product g r)

end Rule30WordCensus
#print axioms Rule30WordCensus.uniform
#print axioms Rule30WordCensus.product
#print axioms Rule30WordCensus.block_census
