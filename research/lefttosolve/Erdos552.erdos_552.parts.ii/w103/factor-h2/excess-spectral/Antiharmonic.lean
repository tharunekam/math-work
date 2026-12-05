import CycleBlocks

/-! An integral eigenfunction of eigenvalue minus two on a finite cycle is
alternating; its value must vanish on an odd cycle. -/
namespace Ramsey552.Antiharmonic
open CycleBlocks

def sign (x : Int) : Int := if x%2=0 then 1 else -1

theorem bits (x : Int) : sign x=1 ∨ sign x= -1 := by unfold sign;split <;> simp

theorem next (x : Int) : sign (x+1)= -sign x := by
  unfold sign;split <;> split <;> omega

theorem prev (x : Int) : sign (x-1)= -sign x := by
  unfold sign;split <;> split <;> omega

theorem alternating {d : Nat} (pos : 0<d) (f : Int→Int) (per : ∀x,f (x+d)=f x)
    (anti : ∀x,f (x+1)+f (x-1)= -2*f x) (i : Nat) : f i=sign i*f 0 := by
  let h := fun x=>sign x*f x
  have periodic (x : Int) : h (x+(d+d : Nat))=h x := by
    unfold h
    have sg : sign (x+(d+d:Nat))=sign x := by unfold sign;split <;> split <;> omega
    rw [sg,show x+(d+d:Nat)=(x+(d:Int))+d by omega,per,per]
  have har (x : Int) : h (x+1)+h (x-1)=h x+h x := by
    have e:=anti x
    unfold h;rw [next,prev]
    rcases bits x with p|p <;> rw [p] <;> simp <;> omega
  have constant (j : Nat) : h j=h 0 := by
    induction j with
    | zero => rfl
    | succ m ih => rw [Int.natCast_succ,harmonic_step (d:=d+d) (by omega) h periodic har,ih]
  have atI := constant i
  change sign (i:Int)*f i=1*f 0 at atI
  rcases bits i with sg|sg <;> rw [sg] at atI ⊢ <;> omega

theorem odd_zero {d : Nat} (odd : d%2=1) (f : Int→Int) (per : ∀x,f (x+d)=f x)
    (anti : ∀x,f (x+1)+f (x-1)= -2*f x) (i : Nat) : f i=0 := by
  have atD := alternating (by omega : 0<d) f per anti d
  have e := per 0
  simp only [Int.zero_add] at e
  have sg : sign d= -1 := by unfold sign;split <;> omega
  rw [sg,e] at atD
  have zero : f 0=0 := by omega
  rw [alternating (by omega : 0<d) f per anti i,zero,Int.mul_zero]

#print axioms alternating
#print axioms odd_zero
end Ramsey552.Antiharmonic
