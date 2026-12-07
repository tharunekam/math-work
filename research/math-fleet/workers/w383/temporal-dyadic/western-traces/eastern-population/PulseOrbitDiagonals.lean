prelude
import Init.Omega
import PulseAutonomous

namespace Rule30PulseDiagonals
open Rule30SharpFlipTransfer (tick)
open Rule30CheckerPulse (checker patch orbit update stationary west_stable unique_center_pulse)

/-- Disagreement from the undisturbed alternating row at physical site j and time j+r. -/
def front (j r : Nat) : Bool := orbit [-2,0] (j+r) (j:Int) ^^ checker (j:Int)

private theorem cancel : ∀ a b c : Bool, tick (!a) b c = !(tick a b c) := by decide

/-- Cells strictly east of the speed-one front retain their background value. -/
theorem untouched (t : Nat) (z : Int) (beyond : (t:Int)<z) :
    orbit [-2,0] t z = checker z := by
  induction t generalizing z with
  | zero =>
    change patch [-2,0] z=_
    have n : z ∉ ([-2,0] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    simp [patch,n]
  | succ t ih =>
    change update (orbit [-2,0] t) z=_
    simpa only [update,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)] using stationary z

/-- Left permutativity keeps the leading diagonal entirely perturbed. -/
theorem earliest (t : Nat) : orbit [-2,0] t (t:Int)=!(checker (t:Int)) := by
  induction t with
  | zero => decide +kernel
  | succ t ih =>
    let z : Int := ((t+1:Nat):Int)
    change update (orbit [-2,0] t) z = !(checker z)
    have west : z-1=(t:Int) := by dsimp [z]; omega
    have mid : (t:Int)<z := by dsimp [z]; omega
    rw [←stationary z]
    simp only [update,west,ih,untouched t z mid,untouched t (z+1) (by omega)]
    exact cancel _ _ _

theorem leading (j : Nat) : front j 0=true := by
  unfold front
  rw [Nat.add_zero,earliest]
  cases checker (j:Int) <;> rfl

theorem center_word (r : Nat) : front 0 r = decide (r=0) := by
  change (orbit [-2,0] (0+r) 0 ^^ checker 0) = decide (r=0)
  rw [Nat.zero_add,unique_center_pulse]
  cases decide (r=0) <;> rfl

theorem east_word (r : Nat) : front 1 r = decide (r<2) := by
  by_cases small : r<2
  · have cases2 : r=0 ∨ r=1 := by omega
    rcases cases2 with rfl | rfl <;> decide +kernel
  · have stable := west_stable (r-2) 1 (by decide)
    rw [show 3+(r-2)=1+r by omega] at stable
    change (orbit [-2,0] (1+r) 1 ^^ checker 1) = decide (r<2)
    rw [stable]
    simp [small]

/-- Direct expansion around an odd or even checker site. -/
private theorem perturb_rule : ∀ o l c r : Bool,
    ((tick ((!o) ^^ l) (o ^^ c) ((!o) ^^ r) ^^ o) ^^ l) =
    (if o then c && !r else !c && r) := by decide

private theorem observed (j r : Nat) :
    orbit [-2,0] (j+r) (j:Int)=(checker (j:Int) ^^ front j r) := by
  unfold front
  cases orbit [-2,0] (j+r) (j:Int) <;> cases checker (j:Int) <;> rfl

private theorem alternating (j : Nat) : checker ((j+1:Nat):Int) = !(checker (j:Int)) := by
  unfold checker
  by_cases odd : (j:Int)%2=1
  · have even : (((j+1:Nat):Int)%2)≠1 := by omega
    simp only [odd,even,decide_true,decide_false] <;> rfl
  · have newodd : (((j+1:Nat):Int)%2)=1 := by omega
    simp only [odd,newodd,decide_true,decide_false] <;> rfl

/-- Each later diagonal is the spatial XOR integral of an explicit function
of the previous two diagonals. This uses the complete autonomous orbit. -/
theorem recurrence (j r : Nat) :
    (front (j+1) (r+2) ^^ front j (r+2)) =
    (if checker ((j+1:Nat):Int) then front (j+1) (r+1) && !(front (j+2) r)
     else !(front (j+1) (r+1)) && front (j+2) r) := by
  let o := checker ((j+1:Nat):Int)
  have left : checker (j:Int) = !o := by
    change checker (j:Int) = !(checker ((j+1:Nat):Int))
    rw [alternating]
    cases checker (j:Int) <;> rfl
  have right : checker ((j+2:Nat):Int) = !o := alternating (j+1)
  have eq := perturb_rule o (front j (r+2)) (front (j+1) (r+1)) (front (j+2) r)
  change ((orbit [-2,0] ((j+1)+(r+2)) ((j+1:Nat):Int) ^^ o) ^^ front j (r+2)) = _
  rw [show (j+1)+(r+2)=(j+(r+2))+1 by omega]
  change ((update (orbit [-2,0] (j+(r+2))) ((j+1:Nat):Int) ^^ o) ^^ front j (r+2))=_
  rw [update,show ((j+1:Nat):Int)-1=(j:Int) by omega,
    show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]
  rw [observed j (r+2)]
  have current := observed (j+1) (r+1)
  have next := observed (j+2) r
  rw [show (j+1)+(r+1)=j+(r+2) by omega] at current
  rw [show (j+2)+r=j+(r+2) by omega] at next
  rw [current,next,left,right]
  exact eq

/-- The first integral has no right input, since that cell is ahead of its front. -/
theorem first_row (j : Nat) :
    (front (j+1) 1 ^^ front j 1) = checker ((j+1:Nat):Int) := by
  let o := checker ((j+1:Nat):Int)
  have left : checker (j:Int) = !o := by
    change checker (j:Int) = !(checker ((j+1:Nat):Int))
    rw [alternating]
    cases checker (j:Int) <;> rfl
  have right : checker ((j+2:Nat):Int) = !o := alternating (j+1)
  change ((update (orbit [-2,0] (j+1)) ((j+1:Nat):Int) ^^ o) ^^ front j 1) = o
  rw [update,show ((j+1:Nat):Int)-1=(j:Int) by omega,
    show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega,
    observed j 1,earliest (j+1),untouched (j+1) _ (by omega),left,right]
  change ((tick ((!o) ^^ front j 1) (!o) (!o) ^^ o) ^^ front j 1)=o
  cases o <;> cases front j 1 <;> rfl

end Rule30PulseDiagonals
#print axioms Rule30PulseDiagonals.untouched
#print axioms Rule30PulseDiagonals.earliest
#print axioms Rule30PulseDiagonals.leading
#print axioms Rule30PulseDiagonals.center_word
#print axioms Rule30PulseDiagonals.east_word
#print axioms Rule30PulseDiagonals.recurrence
#print axioms Rule30PulseDiagonals.first_row
