prelude
import PaidNear

namespace Rule30DisjointCharges
open Rule30PairSeparation (RuleLaw)
open Rule30GapBudget (Fresh reach threshold sumAt bCount fCount yes yes_iff)
open Rule30SharpFlipTransfer (bit)
open Rule30WindowSum (total)

/-- In a long gap the terminal census strip is disjoint from every
near-arrival charge, including charges originating in other gaps. -/
theorem unreserved (x : Nat→Int→Bool) (law : RuleLaw x) (a h s g : Nat) (c : Int)
    (large:90≤s) (old:threshold s≤h) (long:2*(h-r s+1)≤g)
    (left:x a c=true) (right:x a (c+(g:Int))=true)
    (clear:∀z:Int,c<z→z<c+(g:Int)→x a z=false) (i:Nat) (inside:i<reach s) :
    ¬Reserved x a h s (c+(g:Int)-(h:Int)+(i:Int)) := by
  intro ⟨z,early,below,above⟩
  obtain ⟨fresh,d,dp,dh,on,off⟩:=early
  have scale:=Rule30GapBudget.scale s h large old
  have more : 3*s+reach s≤h := by
    have pp : 0<2^s:=Nat.pow_pos (by decide : 0<2)
    have A:=Nat.mul_le_mul_left (reach s+2) (show 4≤4*2^s by omega)
    change (reach s+2)*(4*2^s)≤h at old
    have hs:=Nat.mul_le_mul_left s (show 1≤2*(2^s+1) by omega)
    rw [Nat.mul_one] at hs
    change s≤s*(2*(2^s+1)) at hs
    have g':s≤reach s := by dsimp [reach];omega
    omega
  have zlo:c<z := by dsimp [r,m] at *;omega
  have zhi:z<c+(g:Int) := by omega
  have loc : z+(d:Int)=c+(g:Int) := by
    by_cases le:z+(d:Int)<c+(g:Int)
    · exact False.elim (Bool.noConfusion (on.symm.trans (clear _ (by omega) le)))
    · by_cases lt:c+(g:Int)<z+(d:Int)
      · let j:=(c+(g:Int)-z).toNat
        have hit:=off j (by dsimp [j];omega)
        rw [show z+(j:Int)=c+(g:Int) by dsimp [j];omega] at hit
        exact False.elim (Bool.noConfusion (right.symm.trans hit))
      · omega
  have shape:=Rule30GapBudget.shape x law a h c (c+(g:Int)) z (by omega) (by omega)
    (Or.inl left) (Or.inl right) clear fresh
  dsimp [r,m] at *
  split at shape <;> omega

private theorem cleaned_count (x : Nat→Int→Bool) (a h s n : Nat) (c : Int)
    (safe:∀i,i<n→¬Reserved x a h s (c+(i:Int))) :
    bCount x (a+h) c n=sumAt (fun v=>bit (spare x a h s v)) c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have off:yes (Reserved x a h s (c+(n:Int)))=false := by
      cases v:yes (Reserved x a h s (c+(n:Int))) with
      | false => rfl
      | true => exact False.elim (safe n (by omega) ((yes_iff _).mp v))
    change bCount x (a+h) c n+bit (x (a+h) (c+(n:Int)))=
      sumAt (fun v=>bit (spare x a h s v)) c n+bit (spare x a h s (c+(n:Int)))
    rw [ih (fun i hi=>safe i (by omega))]
    simp [spare,off]

theorem long_gap (x : Nat→Int→Bool) (law : RuleLaw x) (a h s g : Nat) (c : Int)
    (large:90≤s) (old:threshold s≤h) (long:2*(h-r s+1)≤g)
    (left:x a c=true) (right:x a (c+(g:Int))=true)
    (clear:∀z:Int,c<z→z<c+(g:Int)→x a z=false) :
    s*fCount x a h c g≤19*sumAt (fun v=>bit (spare x a h s v)) c g := by
  let w:=c+(g:Int)-(h:Int)
  let B:=fun v=>bit (spare x a h s v)
  have bd:=Rule30GapBudget.scale s h large old
  have hlarge : s≤h := by
    have pp : 0<2^s:=Nat.pow_pos (by decide : 0<2)
    have hs:=Nat.mul_le_mul_left s (show 1≤2*(2^s+1) by omega)
    rw [Nat.mul_one] at hs
    change s≤s*(2*(2^s+1)) at hs
    dsimp [reach] at bd
    omega
  have hg:h≤g := by dsimp [r] at *;omega
  have safe (i:Nat) (hi:i<reach s) := unreserved x law a h s g c large old long left right clear i hi
  have exactB:=cleaned_count x a h s (reach s) w safe
  have sub:=Rule30GapBudget.inside B c g (g-h) (reach s) (by omega)
  rw [show c+((g-h:Nat):Int)=w by dsimp [w];omega] at sub
  change bCount x (a+h) w (reach s)=sumAt B w (reach s) at exactB
  change sumAt B w (reach s)≤sumAt B c g at sub
  have budget:bCount x (a+h) w (reach s)≤sumAt (fun v=>bit (spare x a h s v)) c g := by rw [exactB];exact sub
  by_cases wide:2*h<g
  · have census:=Rule30Leading.excised_census x law a h s 0 (c+(g:Int)) right (by
      intro z lo hi;exact clear z (by omega) hi) old
    rw [Nat.zero_add,Rule30GapBudget.tally_total] at census
    change s≤bCount x (a+h) w (reach s) at census
    have two:=Rule30GapBudget.point_bound (fun i:Nat=>yes (Fresh x a h (c+(i:Int)))) g h (g-h) (by
      intro i hi hit
      have v:=Rule30GapBudget.shape x law a h c (c+(g:Int)) (c+(i:Int)) (by omega) (by omega)
        (Or.inl left) (Or.inl right) clear ((yes_iff _).mp hit)
      rw [if_neg (by omega)] at v
      omega)
    have two':fCount x a h c g≤2 := Nat.le_trans two (by split <;> decide)
    have weight:=Nat.mul_le_mul_left s two'
    omega
  · let e:=2*r s-1
    have census:=Rule30Leading.excised_census x law a h s e (c+(g:Int)) right (by
      intro z lo hi;apply clear z _ hi;dsimp [e,r] at *;omega) old
    rw [Rule30GapBudget.tally_total] at census
    change s≤e+bCount x (a+h) w (reach s) at census
    have one:=Rule30GapBudget.at_most_one x law a h g c (by omega) left right clear
    have weight:=Nat.mul_le_mul_left s one
    dsimp [e,r] at census
    omega

end Rule30DisjointCharges
#print axioms Rule30DisjointCharges.unreserved
#print axioms Rule30DisjointCharges.long_gap
