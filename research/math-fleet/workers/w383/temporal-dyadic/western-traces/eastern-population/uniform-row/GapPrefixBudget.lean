prelude
import PaidVisibleGap

namespace Rule30DisjointCharges
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (Fresh reach threshold fCount sumAt yes yes_iff)
open Rule30ArrivalSeparation (WithSlack)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)

private theorem no_first (x:Nat→Int→Bool) (a h n:Nat) (w:Int)
    (off:∀i,i<n→¬Fresh x a h (w+(i:Int))) : fCount x a h w n=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have b:yes (Fresh x a h (w+(n:Int)))=false := by
      cases v:yes (Fresh x a h (w+(n:Int))) with
      | false=>rfl
      | true=>exact False.elim (off n (by omega) ((yes_iff _).mp v))
    change fCount x a h w n+bit (yes (Fresh x a h (w+(n:Int))))=0
    rw [ih (fun i hi=>off i (by omega)),b]
    rfl

/-- A prefix of any left-clipped bounded initial gap is charged using only early
centers in that prefix and spare black sites up to its old right endpoint. -/
theorem observed_prefix (x:Nat→Int→Bool) (law:RuleLaw x) (a h s g n k:Nat) (c w:Int)
    (large:90≤s) (age:threshold s≤h) (left:x a c=true) (right:x a (c+(g:Int))=true)
    (clear:∀z:Int,c<z→z<c+(g:Int)→x a z=false)
    (limit:k≤n) (incl:c≤w) (incr:w+(n:Int)=c+(g:Int)) :
    s*fCount x a h w k≤s*earlyCount x a h s w k+
      19*sumAt (fun z=>bit (spare x a h s z)) w n := by
  have scale:=Rule30GapBudget.scale s h large age
  have hs:s≤h := by
    have pp:0<(2:Nat)^s:=Nat.pow_pos (by decide : 0<2)
    have l:=Nat.mul_le_mul_left s (show 1≤2*(2^s+1) by omega)
    rw [Nat.mul_one] at l
    dsimp [reach] at scale;omega
  have shape (i:Nat) (hn:i<k) (hit:Fresh x a h (w+(i:Int))) :=
    Rule30GapBudget.shape x law a h c (c+(g:Int)) (w+(i:Int))
      (by omega) (by omega) (Or.inl left) (Or.inl right) clear hit
  by_cases short:g<2*(h-r s+1)
  · have ef:fCount x a h w k≤earlyCount x a h s w k := by
      apply Rule30NearSum.monotone
      intro i hn
      change bit (yes (Fresh x a h (w+(i:Int)))) ≤ bit (yes (WithSlack x a h (r s) (w+(i:Int))))
      cases b:yes (Fresh x a h (w+(i:Int))) with
      | false=>exact Nat.zero_le _
      | true=>
        have fresh:Fresh x a h (w+(i:Int)):=(yes_iff _).mp b
        have mid:=shape i hn fresh
        rw [if_pos (by dsimp [r] at *;omega)] at mid
        have early:WithSlack x a h (r s) (w+(i:Int)) := by
          refine ⟨fresh,n-i,by omega,by dsimp [r] at *;omega,?_,?_⟩
          · rwa [show w+(i:Int)+((n-i:Nat):Int)=c+(g:Int) by omega]
          · intro j hj;exact clear _ (by omega) (by omega)
        rw [(yes_iff _).mpr early]
        exact Nat.le_refl _
    have wt:=Nat.mul_le_mul_left s ef
    omega
  · by_cases marked:∃i,i<k ∧ Fresh x a h (w+(i:Int))
    · obtain ⟨i,hn,on⟩:=marked
      have mid:=shape i hn on
      have lo:w≤c+(g:Int)-(h:Int)+((if 2*h<g then 0 else 2*r s-1 : Nat):Int) := by
        by_cases wide:2*h<g
        · rw [if_pos wide];rw [if_neg (by omega)] at mid;omega
        · rw [if_neg wide];rw [if_pos (by omega)] at mid;dsimp [r] at *;omega
      have b:=paid_visible x law a h s g n c w large age (by omega) left right clear
        incl (by omega) lo (by omega)
      have pre:=Rule30NearSum.prefix_le (fun i:Nat=>bit (yes (Fresh x a h (w+(i:Int))))) k n limit
      have scaleK:=Nat.mul_le_mul_left s pre
      change s*fCount x a h w k≤s*fCount x a h w n at scaleK
      omega
    · have z:=no_first x a h k w (fun i hi hit=>marked ⟨i,hi,hit⟩)
      rw [z,Nat.mul_zero]
      exact Nat.zero_le _

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.observed_prefix
