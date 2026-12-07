prelude
import LocalRecurrence

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)

private theorem translated (f : Int→Nat) (p n : Nat) (w : Int)
    (periodic : ∀z,f (z+(p:Int))=f z) : sumAt f (w+(p:Int)) n=sumAt f w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumAt f (w+(p:Int)) n+f (w+(p:Int)+(n:Int))=
        sumAt f w n+f (w+(n:Int))
    rw [ih,show w+(p:Int)+(n:Int)=w+(n:Int)+(p:Int) by omega,periodic]

private theorem repeat_sum (f : Int→Nat) (p m : Nat) (w : Int)
    (periodic : ∀z,f (z+(p:Int))=f z) : sumAt f w (m*p)=m*sumAt f w p := by
  induction m with
  | zero => simp [sumAt,total]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm (m*p) p,sumAt_append,translated f p (m*p) w periodic,ih,Nat.succ_mul,Nat.add_comm]

/-- A spatially periodic initial row at a suffices; the future inherits its
period by the local update rule, with no assumption on the temporal cycle. -/
theorem periodic_window (x : Nat→Int→Bool) (law : RuleLaw x) (a h s p : Nat) (w : Int)
    (large : 90≤s) (old : threshold s≤h) (rep : ∀z:Int,x a (z+(p:Int))=x a z) :
    s*fCount x a h w p≤60*bCount x (a+h) w p := by
  have shift (k : Nat) (z : Int) : x (a+k) (z+(p:Int))=x (a+k) z := by
    induction k generalizing z with
    | zero => simpa only [Nat.add_zero] using rep z
    | succ k ih =>
      rw [Nat.add_succ,law,law (a+k) z,
        show z+(p:Int)-1=z-1+(p:Int) by omega,show z+(p:Int)+1=z+1+(p:Int) by omega,
        ih (z-1),ih z,ih (z+1)]
  have pf (z : Int) : bit (yes (Fresh x a h (z+(p:Int))))=bit (yes (Fresh x a h z)) := by
    have eq : Fresh x a h (z+(p:Int)) ↔ Fresh x a h z := by
      unfold Fresh Rule30WhiteWall.arrival Rule30WhiteWall.white
      simp only [shift]
    rw [propext eq]
  let c:=60*(4*h+2)
  let m:=c+1
  have est:=interval x law a h s (m*p) w large old
  change s*sumAt (fun z=>bit (yes (Fresh x a h z))) w (m*p)≤
    60*(sumAt (fun z=>bit (x (a+h) z)) w (m*p)+(4*h+2)) at est
  rw [repeat_sum _ p m w pf,repeat_sum _ p m w (fun z=>congrArg bit (shift h z))] at est
  change s*(m*fCount x a h w p)≤60*(m*bCount x (a+h) w p+(4*h+2)) at est
  rw [Nat.mul_left_comm s m,Nat.mul_add,Nat.mul_left_comm 60 m] at est
  change m*(s*fCount x a h w p)≤m*(60*bCount x (a+h) w p)+c at est
  by_cases goal : s*fCount x a h w p≤60*bCount x (a+h) w p
  · exact goal
  · have gt:=Nat.mul_le_mul_left m (show 60*bCount x (a+h) w p+1≤s*fCount x a h w p by omega)
    rw [Nat.mul_add,Nat.mul_one] at gt
    dsimp [m] at gt est
    omega

end Rule30GapBudget
#print axioms Rule30GapBudget.periodic_window
