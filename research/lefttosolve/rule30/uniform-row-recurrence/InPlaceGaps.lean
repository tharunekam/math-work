prelude
import UniformRowReturns

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw)
open Rule30SharpFlipTransfer (bit)

/-- An inequality between additive interval counts propagates from adjacent
black endpoints to every pair of black endpoints by subdivision. -/
private theorem glue (old : Int→Bool) (f g : Int→Nat→Nat)
    (fa : ∀c k n,f c (k+n)=f c k+f (c+(k:Int)) n)
    (ga : ∀c k n,g c (k+n)=g c k+g (c+(k:Int)) n)
    (gap : ∀(c:Int) (n:Nat),old c=true→old (c+(n:Int))=true→
      (∀z:Int,c<z→z<c+(n:Int)→old z=false)→f c n≤g c n)
    (c : Int) (n : Nat) (left : old c=true) (right : old (c+(n:Int))=true) :
    f c n≤g c n := by
  induction n using Nat.strongRecOn generalizing c with
  | _ n ih =>
    by_cases pos : ∃k:Nat,0<k ∧ k<n ∧ old (c+(k:Int))=true
    · obtain ⟨k,kp,kn,mid⟩:=pos
      let d:=n-k
      have kd : k+d=n := by dsimp [d];omega
      have ends : c+(k:Int)+(d:Int)=c+(n:Int) := by omega
      have a:=ih k kn c left mid
      have b:=ih d (by dsimp [d];omega) (c+(k:Int)) mid (by rwa [ends])
      rw [←kd,fa,ga]
      exact Nat.add_le_add a b
    · apply gap c n left right
      intro z lo hi
      let k:=(z-c).toNat
      have eq:c+(k:Int)=z := by dsimp [k];omega
      cases b : old z with
      | false => rfl
      | true => exact False.elim (pos ⟨k,by dsimp [k];omega,by dsimp [k];omega,by rwa [eq]⟩)

/-- Every long-gap charging interval is contained in its own initial gap.
Thus both sides use exactly the same laboratory interval. -/
theorem interior_in_place (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (c : Int)
    (large : 90≤s) (old : threshold s≤h) (left : x a c=true) (right : x a (c+(n:Int))=true) :
    s*fCount x a h c n≤s*eCount x a h s c n+12*bCount x (a+h) c n := by
  apply glue (x a) (fun c n=>s*fCount x a h c n)
    (fun c n=>s*eCount x a h s c n+12*bCount x (a+h) c n) _ _ _ c n left right
  · intro c k n
    simp only [f_append,Nat.mul_add]
  · intro c k n
    simp only [e_append,b_append,Nat.mul_add];omega
  · intro c n l r clear
    by_cases short : n<2*(h-radius s+1)
    · have bd:=Nat.mul_le_mul_left s (short_gap x law a h s n c large old short l r clear)
      omega
    · have bounds:=scale s h large old
      have pop:=far_gap x law a h s n c old bounds.1 bounds.2.1 (by omega) l r clear
        (fun i:Nat=>yes (Fresh x a h (c+(i:Int)))) (fun _ _ v=>(yes_iff _).mp v)
      change s*fCount x a h c n≤12*bCount x (a+h) (c+(n:Int)-(h:Int)) (reach s) at pop
      have hn:h≤n := by omega
      have sub:=inside (fun z=>bit (x (a+h) z)) c n (n-h) (reach s) (by omega)
      change bCount x (a+h) (c+((n-h:Nat):Int)) (reach s)≤bCount x (a+h) c n at sub
      rw [show c+((n-h:Nat):Int)=c+(n:Int)-(h:Int) by omega] at sub
      omega

end Rule30GapBudget
#print axioms Rule30GapBudget.interior_in_place
