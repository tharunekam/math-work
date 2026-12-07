prelude
import VisibleGap

namespace Rule30DisjointCharges
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (sumAt fCount reach threshold Fresh yes yes_iff)
open Rule30SharpFlipTransfer (bit)

/-- Pay all first arrivals in a clipped portion of an original long gap when
its census suffix is visible in that portion. -/
theorem paid_visible (x:Nat→Int→Bool) (law:RuleLaw x) (a h s g n:Nat) (c w:Int)
    (large:90≤s) (age:threshold s≤h) (long:2*(h-r s+1)≤g)
    (left:x a c=true) (right:x a (c+(g:Int))=true)
    (clear:∀z:Int,c<z→z<c+(g:Int)→x a z=false)
    (incl:c≤w) (incr:w+(n:Int)≤c+(g:Int))
    (lo:w≤c+(g:Int)-(h:Int)+((if 2*h<g then 0 else 2*r s-1 : Nat):Int))
    (hi:c+(g:Int)-(h:Int)+(reach s:Int)≤w+(n:Int)) :
    s*fCount x a h w n≤19*sumAt (fun z=>bit (spare x a h s z)) w n := by
  have shape (i:Nat) (hn:i<n) (hit:yes (Fresh x a h (w+(i:Int)))=true) :=
    Rule30GapBudget.shape x law a h c (c+(g:Int)) (w+(i:Int))
      (by omega) (by omega) (Or.inl left) (Or.inl right) clear ((yes_iff _).mp hit)
  by_cases wide:2*h<g
  · rw [if_pos wide] at lo
    have budget:=visible_suffix x law a h s g 0 n c w large age long left right clear
      (by omega) (Nat.zero_le _) lo hi
    have lim:=Rule30GapBudget.point_bound (fun i=>yes (Fresh x a h (w+(i:Int)))) n
      ((c+(h:Int)-w).toNat) ((c+(g:Int)-(h:Int)-w).toNat) (by
        intro i hn hit
        have v:=shape i hn hit
        rw [if_neg (by omega)] at v
        omega)
    have cap:fCount x a h w n≤2:=Nat.le_trans lim (by split <;> decide)
    have scaled:=Nat.mul_le_mul_left s cap
    omega
  · rw [if_neg wide] at lo
    have rr:2*r s-1≤reach s := by
      have pos:0<(2:Nat)^s:=Nat.pow_pos (by decide : 0<2)
      have scale:=Nat.mul_le_mul_left s (show 1≤2*(2^s+1) by omega)
      rw [Nat.mul_one] at scale
      dsimp [r,reach];omega
    have budget:=visible_suffix x law a h s g (2*r s-1) n c w large age long left right clear
      (by dsimp [r] at *;omega) rr lo hi
    let mid:=((c+c+(g:Int))/2-w).toNat
    have lim:=Rule30GapBudget.point_bound (fun i=>yes (Fresh x a h (w+(i:Int)))) n mid mid (by
      intro i hn hit
      have v:=shape i hn hit
      rw [if_pos (by omega)] at v
      exact Or.inl (by dsimp [mid];omega))
    have cap:fCount x a h w n≤1:=Nat.le_trans lim (by simp)
    have scaled:=Nat.mul_le_mul_left s cap
    dsimp [r] at budget
    omega

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.paid_visible
