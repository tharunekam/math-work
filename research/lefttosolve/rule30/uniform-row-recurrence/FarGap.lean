prelude
import FrontExcision
import ArrivalTally
import NearSum

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw)
open Rule30Leading (tally excised_census)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)

def reach (s : Nat) := s*(2*(2^s+1))+2
def radius (s : Nat) := 3*s/8
def threshold (s : Nat) := (reach s+2)*(4*2^s)

theorem tally_total (f : Nat→Bool) (n : Nat) :
    tally f n=total (fun i=>bit (f i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally,total,bit,ih]

theorem far_gap (x : Nat→Int→Bool) (law : RuleLaw x) (a h s g : Nat) (c : Int)
    (old : threshold s≤h) (rpos : 0<radius s) (rh : radius s≤h)
    (far : 2*(h-radius s+1)≤g)
    (left : x a c=true) (right : x a (c+(g:Int))=true)
    (blank : ∀w:Int,c<w→w<c+(g:Int)→x a w=false)
    (P : Nat→Bool)
    (fresh : ∀i,i<g→P i=true →
      (∀k<h,x (a+k) (c+(i:Int))=false) ∧ x (a+h) (c+(i:Int))=true) :
    s*total (fun i=>bit (P i)) g ≤
      12*total (fun j:Nat=>bit (x (a+h) (c+(g:Int)-(h:Int)+(j:Int)))) (reach s) := by
  let e:=2*radius s-1
  have src (z : Int) (lo : c+(g:Int)-2*(h:Int)+(e:Int)≤z) (hi:z<c+(g:Int)) :
      x a z=false := by
    apply blank z _ hi
    dsimp [e] at lo
    omega
  have cut:=excised_census x law a h s e (c+(g:Int)) right src old
  change s≤e+tally _ (reach s) at cut
  rw [tally_total] at cut
  have small:=Rule30ArrivalTally.one_gap x law a h g c left right blank P fresh
  change total (fun i=>bit (P i)) g≤3 at small
  have three:=Nat.mul_le_mul_left s small
  dsimp [e,radius] at cut
  omega

end Rule30GapBudget
#print axioms Rule30GapBudget.tally_total
#print axioms Rule30GapBudget.far_gap
