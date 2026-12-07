prelude
import FirstArrival

namespace Rule30DoubleBoundary
open Rule30PairSeparation (RuleLaw)
open Rule30FirstArrival (left_corner right_corner empty_cone)

def evolution (f:Int→Bool) : Nat→Int→Bool
  | 0 => f
  | t+1 => fun z=>evolution f t (z-1) ^^ (evolution f t z || evolution f t (z+1))

/-- For every width n+2 and horizon h one finite two-black seed realizes
two isolated fresh endpoints, with the entire intervening terminal interval
white and all its sites white at every earlier time. -/
theorem sharp_two (h n:Nat) : ∃x:Nat→Int→Bool, RuleLaw x ∧
    (∀z:Int,x 0 z=decide (z=0 ∨ z=((2*h+n+1:Nat):Int))) ∧
    (∀t:Nat,t<h→∀j:Nat,j≤n+1→x t ((h:Int)+(j:Int))=false) ∧
    ∀j:Nat,j≤n+1→x h ((h:Int)+(j:Int))=decide (j=0 ∨ j=n+1) := by
  let g:=2*h+n+1
  let f:=fun z:Int=>decide (z=0 ∨ z=(g:Int))
  let x:=evolution f
  have law:RuleLaw x := fun _ _=>rfl
  have blank (z:Int) (lo:0<z) (hi:z<(g:Int)) : x 0 z=false := by
    change decide (z=0 ∨ z=(g:Int))=false
    simp [show z≠0 by omega,show z≠(g:Int) by omega]
  refine ⟨x,law,fun _=>rfl,?_,?_⟩
  · intro t ht j hj
    simpa only [Nat.zero_add] using empty_cone x law 0 t ((h:Int)+(j:Int)) (fun w a b=>blank w (by omega) (by dsimp [g];omega))
  · intro j hj
    by_cases first:j=0
    · subst j
      have v:=left_corner x law 0 h (h:Int) (by
        change decide ((h:Int)-(h:Int)=0 ∨ (h:Int)-(h:Int)=(g:Int))=true
        simp) (fun w a b=>blank w (by omega) (by dsimp [g];omega))
      simpa using v
    by_cases last:j=n+1
    · have v:=right_corner x law 0 h ((h:Int)+(j:Int)) (by
        change decide ((h:Int)+(j:Int)+(h:Int)=0 ∨ (h:Int)+(j:Int)+(h:Int)=(g:Int))=true
        simp [show (h:Int)+(j:Int)+(h:Int)=(g:Int) by dsimp [g];omega])
        (fun w a b=>blank w (by omega) (by dsimp [g];omega))
      simpa [last] using v
    · have v:=empty_cone x law 0 h ((h:Int)+(j:Int)) (fun w a b=>blank w (by omega) (by dsimp [g];omega))
      simpa [first,last] using v

end Rule30DoubleBoundary
#print axioms Rule30DoubleBoundary.sharp_two
