import ThueGreen
import EdgeForcing

namespace Rule30CoarseGreen

open Rule30ThueGreen (green cumulative phase)
open Rule30DyadicAnd (Orbit lin)
open Rule30DyadicEdges (ForcedLaw)

private theorem shuffle (a b c e f g h : Bool) :
    (((a ^^ (b ^^ c)) ^^ h) ^^ (e ^^ (f ^^ g))) =
      (((a ^^ e) ^^ ((b ^^ f) ^^ (c ^^ g))) ^^ h) := by
  revert a b c e f g h
  decide +kernel

theorem cumulative_step (n : Nat) (i : Int) :
    cumulative (n+1) i =
      ((cumulative n i ^^ (cumulative n (i-1) ^^ cumulative n (i-2))) ^^ decide (i=0)) := by
  induction n generalizing i with
  | zero => simp [cumulative,green]
  | succ n ih =>
    change (cumulative (n+1) i ^^ green (n+1) i)=_
    conv => lhs; rw [ih i]
    simp only [green,cumulative]
    exact shuffle _ _ _ _ _ _ _

def ray (a : Int) (n : Nat) (i : Int) := cumulative n ((n:Int)-1-i+a)
def flash (a : Int) : Orbit
  | 0,_ => false
  | n+1,i => green n ((n:Int)-i+a)

theorem traveling (a : Int) : ForcedLaw (ray a) (fun n i=>decide (i=(n:Int)+a)) := by
  intro n i
  unfold ray
  rw [cumulative_step]
  unfold lin
  rw [show ((n+1:Nat):Int)-1-i+a=(n:Int)-1-(i-1)+a by omega,
    show (n:Int)-1-(i-1)+a-1=(n:Int)-1-i+a by omega,
    show (n:Int)-1-(i-1)+a-2=(n:Int)-1-(i+1)+a by omega]
  congr 2
  apply propext
  omega

theorem impulse (a : Int) : ForcedLaw (flash a) (fun n i=>decide (n=0 ∧ i=a)) := by
  intro n i
  cases n with
  | zero =>
    simp only [flash,green,lin,Bool.false_xor,true_and]
    congr 1
    apply propext
    omega
  | succ n =>
    simp only [flash,green,lin,Nat.succ_ne_zero,false_and,decide_false,Bool.xor_false]
    rw [show ((n+1:Nat):Int)-i+a=(n:Int)-(i-1)+a by omega,
      show (n:Int)-(i-1)+a-1=(n:Int)-i+a by omega,
      show (n:Int)-(i-1)+a-2=(n:Int)-(i+1)+a by omega]

theorem reflected (f s : Orbit) (h : ForcedLaw f s) :
    ForcedLaw (fun n i=>f n (-i)) (fun n i=>s n (-i)) := by
  intro n i
  change f (n+1) (-i)=(lin (f n (-(i-1))) (f n (-i)) (f n (-(i+1))) ^^ s n (-i))
  rw [h]
  unfold lin
  rw [show -(i-1)= -i+1 by omega,show -(i+1)= -i-1 by omega]
  cases f n (-i-1) <;> cases f n (-i) <;> cases f n (-i+1) <;> rfl

/-- The shifted traveling source and the short initial impulse have complementary
last Green coefficients at the center. -/
theorem shifted_phase (n : Nat) : (ray (-1) (n+1) 0 ^^ flash (-1) (n+1) 0)=phase n := by
  unfold ray phase
  simp only [flash,cumulative]
  rw [show ((n+1:Nat):Int)-1-0+(-1)=(n:Int)-1 by omega,
    show (n:Int)-0+(-1)=(n:Int)-1 by omega]
  cases cumulative n ((n:Int)-1) <;> cases green n ((n:Int)-1) <;> rfl

end Rule30CoarseGreen

#print axioms Rule30CoarseGreen.cumulative_step
#print axioms Rule30CoarseGreen.traveling
#print axioms Rule30CoarseGreen.impulse
#print axioms Rule30CoarseGreen.reflected
#print axioms Rule30CoarseGreen.shifted_phase
