prelude
import GapInduction
import ExteriorReturns

namespace Rule30GapBudget
open Rule30PairSeparation (RuleLaw)
open Rule30SharpFlipTransfer (bit)

/-- For every finite nonempty starting row, uniformly in its width or shape,
at most 60/s of terminal black sites are first arrivals after h ticks.
Both counts run over the entire possible nonwhite terminal support. -/
theorem finite_row (x : Nat→Int→Bool) (law : RuleLaw x) (a h s n : Nat) (c : Int)
    (large : 90≤s) (old : threshold s≤h)
    (left : x a c=true) (right : x a (c+(n:Int))=true)
    (west : ∀z:Int,z<c→x a z=false) (east : ∀z:Int,c+(n:Int)<z→x a z=false) :
    s*fCount x a h (c-(h:Int)) (h+n+h+1) ≤
      60*bCount x (a+h) (c-(h:Int)) (h+n+h+1) := by
  let t:=a+h
  let w:=c-(h:Int)
  let N:=h+n+h+1
  let H:=reach s
  have bs:=scale s h large old
  have census:=Rule30Leading.excised_census x law a h s 0 c left (fun z _ lt=>west z lt) old
  rw [Nat.zero_add,tally_total] at census
  change s≤bCount x t w H at census
  have insideBlock:=interior x law a h s n c large old left right
  change s*fCount x a h c n≤s*eCount x a h s c n+12*bCount x t (w+(H:Int)) n at insideBlock
  have lext:=exterior_left x law a h c left west
  have rext:=exterior_right x law a h (c+(n:Int)) right east
  have lef:=Nat.mul_le_mul_left s lext
  have rig:=Nat.mul_le_mul_left s rext
  rw [Nat.mul_one] at lef rig
  change s*fCount x a h w h≤s at lef
  have near:=near_actual x law a h s n c large old
  let m:=radius s/9
  have nb:=inside (fun z=>bit (x t z)) w N (h+1) (n+2*m)
    (by dsimp [N,m];omega)
  change bCount x t (w+((h+1:Nat):Int)) (n+2*m)≤bCount x t w N at nb
  rw [show w+((h+1:Nat):Int)=c+1 by dsimp [w];omega] at nb
  change s*eCount x a h s c n≤48*bCount x t (c+1) (n+2*m) at near
  have both:=Rule30NearSum.prefix_le (fun i:Nat=>bit (x t (w+(i:Int)))) (H+n) N
    (by dsimp [H,N];omega)
  change bCount x t w (H+n)≤bCount x t w N at both
  rw [b_append] at both
  have f1:=f_append x a h w h n
  have f2:=f_append x a h w (h+n) (h+1)
  rw [show w+(h:Int)=c by dsimp [w];omega] at f1
  rw [show w+((h+n:Nat):Int)=c+(n:Int) by dsimp [w];omega,f1] at f2
  change fCount x a h w N=fCount x a h w h+fCount x a h c n+fCount x a h (c+(n:Int)) (h+1) at f2
  change s*fCount x a h w N≤60*bCount x t w N
  rw [f2,Nat.mul_add,Nat.mul_add]
  omega

/-- The genuine single-black-seed orbit satisfies the same rowwise estimate
for the preceding h ticks at every age a+h, with no dependence on a. -/
theorem singleton_row (x : Nat→Int→Bool) (law : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (a h s : Nat)
    (large : 90≤s) (old : threshold s≤h) :
    s*fCount x a h (-((a+h:Nat):Int)) (2*(a+h)+1)≤
      60*bCount x (a+h) (-((a+h:Nat):Int)) (2*(a+h)+1) := by
  have on : x 0 0=true := by simp [seed]
  have zero (w : Int) (ne : w≠0) : x 0 w=false := by simp [seed,ne]
  have lw:=Rule30FirstArrival.right_corner x law 0 a (-(a:Int))
    (by rw [show -(a:Int)+(a:Int)=0 by omega];exact on) (fun w lo hi=>zero w (by omega))
  have rw_:=Rule30FirstArrival.left_corner x law 0 a (a:Int)
    (by simpa using on) (fun w lo hi=>zero w (by omega))
  rw [Nat.zero_add] at lw rw_
  have outside (z : Int) (out : z< -(a:Int) ∨ (a:Int)<z) : x a z=false := by
    have bound:=Rule30FirstArrival.empty_cone x law 0 a z (fun w lo hi=>zero w (by omega))
    simpa using bound
  have r:=finite_row x law a h s (2*a) (-(a:Int)) large old lw
    (by rwa [show -(a:Int)+((2*a:Nat):Int)=(a:Int) by omega])
    (fun z lo=>outside z (Or.inl lo)) (fun z hi=>outside z (Or.inr (by omega)))
  simpa only [show -(a:Int)-(h:Int)= -((a+h:Nat):Int) by omega,
    show h+2*a+h+1=2*(a+h)+1 by omega] using r

end Rule30GapBudget
#print axioms Rule30GapBudget.finite_row
#print axioms Rule30GapBudget.singleton_row
