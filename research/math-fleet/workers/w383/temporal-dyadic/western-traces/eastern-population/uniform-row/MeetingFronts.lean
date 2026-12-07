prelude
import FirstArrival

namespace Rule30MeetingFronts
open Rule30PairSeparation (RuleLaw)
open Rule30FirstArrival (empty_cone left_corner right_corner)

/-- The cell immediately behind a right-moving front flips on every step. -/
def toggled (b : Bool) : Nat → Bool
  | 0 => b
  | d+1 => !(toggled b d)

theorem behind_left (x : Nat→Int→Bool) (law : RuleLaw x) (a d : Nat) (c : Int)
    (on:x a c=true) (clear:∀w:Int,c<w→w≤c+2*(d:Int)→x a w=false) :
    x (a+d) (c+(d:Int)-1)=toggled (x a (c-1)) d := by
  induction d with
  | zero => simp [toggled]
  | succ d ih =>
    have prev:=ih (fun w lo hi=>clear w lo (by omega))
    have front:=left_corner x law a d (c+(d:Int))
      (by simpa only [show c+(d:Int)-(d:Int)=c by omega] using on)
      (fun w lo hi=>clear w (by omega) (by omega))
    rw [show c+((d+1:Nat):Int)-1=c+(d:Int) by omega,Nat.add_succ,law,front,prev]
    simp [toggled]

/-- At the first contact between two equally distant nearest black sites
the center stays white, the eastern neighbor is black, and the very next
center bit is determined by just one old cell beyond the western front. -/
theorem contact (x : Nat→Int→Bool) (law : RuleLaw x) (a d : Nat) (z : Int)
    (L:x a (z-(d:Int)-1)=true) (R:x a (z+(d:Int)+1)=true)
    (clear:∀w:Int,z-(d:Int)-1<w→w<z+(d:Int)+1→x a w=false) :
    x (a+d+1) z=false ∧ x (a+d+1) (z+1)=true ∧
      x (a+d+2) z=toggled (x a (z-(d:Int)-2)) d := by
  have left:=left_corner x law a d (z-1)
    (by rwa [show z-1-(d:Int)=z-(d:Int)-1 by omega])
    (fun w lo hi=>clear w (by omega) (by omega))
  have right:=right_corner x law a d (z+1)
    (by rwa [show z+1+(d:Int)=z+(d:Int)+1 by omega])
    (fun w lo hi=>clear w (by omega) (by omega))
  have mid:=empty_cone x law a d z (fun w lo hi=>clear w (by omega) (by omega))
  have behind:=behind_left x law a d (z-(d:Int)-1) L
    (fun w lo hi=>clear w lo (by omega))
  rw [show z-(d:Int)-1+(d:Int)-1=z-1-1 by omega,
    show z-(d:Int)-1-1=z-(d:Int)-2 by omega] at behind
  have mz : x (a+d+1) z=false := by rw [law,left,mid,right];rfl
  have mr : x (a+d+1) (z+1)=true := by
    rw [law,show z+1-1=z by omega,mid,right];simp
  refine ⟨mz,mr,?_⟩
  rw [law (a+d+1),mz,mr,law (a+d) (z-1),left,behind]
  cases toggled (x a (z-(d:Int)-2)) d <;> rfl

end Rule30MeetingFronts
#print axioms Rule30MeetingFronts.behind_left
#print axioms Rule30MeetingFronts.contact
